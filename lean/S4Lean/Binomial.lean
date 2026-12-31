import S4Lean.Weights
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Uniform bit patterns from coordinate flips

The bijections below need not commute or be involutions. For a column that
sees at most one row in each component, complementing a component gives a
bijection with exactly the required effect on the bits in that column.
-/

namespace Sigma4

open Finset

/-- Every subset of the coordinate set occurs equally often as the support. -/
theorem equal_support_count {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (s : Finset I) :
    (univ.filter (fun x : A => univ.filter (fun i => bit x i) = s)).card =
      (univ.filter (fun x : A => univ.filter (fun i => bit x i) = ∅)).card := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    refine Eq.trans (Finset.card_equiv (flip i) ?_) ih
    intro x
    simp only [mem_filter, mem_univ, true_and, Finset.ext_iff]
    apply forall_congr'
    intro j
    by_cases h : j = i
    · subst j
      simp [hi, hflip]
    · simp [h, hfix i j x (Ne.symm h)]

/-- The exact binomial law, with denominators cleared. Valid for any `k`,
including `k > Fintype.card I`, and also when `A` is empty. -/
theorem binomial_count {A I : Type*} [Fintype A] [Fintype I]
    (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (k : ℕ) :
    (univ.filter (fun x : A => (∑ i, if bit x i then 1 else 0 : ℕ) = k)).card *
        2 ^ Fintype.card I = Fintype.card A * Nat.choose (Fintype.card I) k := by
  classical
  let supp (x : A) := univ.filter (fun i => bit x i)
  let c := (univ.filter (fun x : A => supp x = ∅)).card
  have count (t : Finset (Finset I)) :
      (univ.filter (fun x : A => supp x ∈ t)).card = t.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter]
    exact sum_const_nat fun s _ => equal_support_count bit flip hflip hfix s
  have all := count univ
  simp only [mem_univ, filter_true, card_univ, Fintype.card_finset] at all
  have layer := count (univ.powersetCard k)
  simp only [mem_powersetCard_univ, card_powersetCard, card_univ] at layer
  simp only [sum_boole, Nat.cast_id]
  change (univ.filter (fun x : A => (supp x).card = k)).card * _ = _
  rw [layer, all]
  ac_rfl

/-- Weights of a binomial column with an exact log-loss formula. -/
theorem binom_weight_exists {A I : Type*} [Fintype A] [Fintype I]
    (d : ℕ) (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (f : A → Fin (d+1)) (hf : ∀ a, (f a).val = ∑ i, if bit a i then 1 else 0)
    (hd : Fintype.card I = d) :
    ∃ w : Fin (d+1) → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b ≤ 1) ∧ (∀ a, 0 < w (f a)) ∧
      ∑ a, -Real.log (w (f a)) = (Fintype.card A : ℝ) *
        ∑ j : Fin (d+1), (↑(d.choose j.val) / (2 : ℝ) ^ d) *
          (-Real.log (↑(d.choose j.val) / (2 : ℝ) ^ d)) := by
  let w (b : Fin (d+1)) := ↑(d.choose b.val) / (2 : ℝ) ^ d
  have wp (b : Fin (d+1)) : 0 < w b := by
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ b.isLt)))
      (pow_pos zero_lt_two _)
  refine ⟨w, fun b => (wp b).le, ?_, fun a => wp (f a), ?_⟩
  · unfold w
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (d.choose) (d+1),
        Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)]
  · have freq (b : Fin (d+1)) :
        ((univ.filter (fun a => f a = b)).card : ℝ) = Fintype.card A * w b := by
      have h := binomial_count bit flip hflip hfix b.val
      rw [hd] at h
      have eq : (fun a => f a = b) =
          (fun a => (∑ i, if bit a i then 1 else 0 : ℕ) = b.val) := by
        funext a
        rw [← hf a, Fin.val_inj]
      unfold w
      rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ two_ne_zero)]
      have h' : (univ.filter (fun a => f a = b)).card * 2 ^ d =
          Fintype.card A * Nat.choose d b.val := by simpa [eq] using h
      exact_mod_cast h'
    rw [← sum_fiberwise' univ f (fun b => -Real.log (w b)), mul_sum]
    apply sum_congr rfl
    intro b _
    rw [sum_const, nsmul_eq_mul, freq, mul_assoc]

/-- Every binomial column passing the integer test supplies a normalized
weight with the certified mean loss. -/
theorem binom_weight_bound {A I : Type*} [Fintype A] [Fintype I]
    (d : ℕ) (bit : A → I → Bool) (flip : I → A ≃ A)
    (hflip : ∀ (i : I) (x : A), bit (flip i x) i = !(bit x i))
    (hfix : ∀ (i j : I) (x : A), i ≠ j → bit (flip i x) j = bit x j)
    (f : A → Fin (d+1)) (hf : ∀ a, (f a).val = ∑ i, if bit a i then 1 else 0)
    (hd : Fintype.card I = d) (c : ℕ)
    (h : 256 * d * 2 ^ d ≤ c * 2 ^ d + ∑ j : Fin (d+1),
      (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256)) :
    ∃ w : Fin (d+1) → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b ≤ 1) ∧ (∀ a, 0 < w (f a)) ∧
      ∑ a, -Real.log (w (f a)) ≤ (Fintype.card A : ℝ) * ((c : ℝ) * Real.log 2 / 256) := by
  obtain ⟨w, hw, ht, hp, hl⟩ := binom_weight_exists d bit flip hflip hfix f hf hd
  exact ⟨w, hw, ht, hp, hl.trans_le (mul_le_mul_of_nonneg_left
    (binomLoss_bound d c h) (Nat.cast_nonneg _))⟩

end Sigma4
