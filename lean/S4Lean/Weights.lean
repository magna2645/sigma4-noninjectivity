import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# A weighted pigeonhole principle

Each coordinate may be assigned an arbitrary nonnegative subprobability weight.
These weights need not be the actual distributions of the coordinates. No
independence of the output coordinates is required.
-/

open Finset

namespace Sigma4

variable {A : Type*} {Q : Type*} [Fintype A] [Fintype Q] [DecidableEq Q]
    {B : Q → Type*} [∀ j, Fintype (B j)]

/-- Under injectivity the mass of the observed outputs is at most one. -/
theorem mass_le_one (F : A → ∀ j, B j) (w : ∀ j, B j → ℝ)
    (hw : ∀ j b, 0 ≤ w j b) (ht : ∀ j, ∑ b, w j b ≤ 1)
    (hi : Function.Injective F) :
    ∑ a, ∏ j, w j (F a j) ≤ 1 := by
  classical
  calc
    _ = ∑ f ∈ univ.image F, ∏ j, w j (f j) :=
      (sum_image (f := fun f : ∀ j, B j => ∏ j, w j (f j)) hi.injOn).symm
    _ ≤ ∑ f : ∀ j, B j, ∏ j, w j (f j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ =>
        prod_nonneg fun j _ => hw j (f j))
    _ = ∏ j, ∑ b, w j b := (Fintype.prod_sum w).symm
    _ ≤ 1 := prod_le_one (fun j _ => sum_nonneg fun b _ => hw j b) (fun j _ => ht j)

variable [Nonempty A]

/-- Apply `log x ≤ x - 1` to cardinality times mass, then sum. -/
theorem log_card_le_loss (F : A → ∀ j, B j) (w : ∀ j, B j → ℝ)
    (loss : Q → ℝ) (hw : ∀ j b, 0 ≤ w j b) (ht : ∀ j, ∑ b, w j b ≤ 1)
    (hp : ∀ a j, 0 < w j (F a j))
    (hl : ∀ j, ∑ a, -Real.log (w j (F a j)) ≤ (Fintype.card A : ℝ) * loss j)
    (hi : Function.Injective F) : Real.log (Fintype.card A) ≤ ∑ j, loss j := by
  let n := (Fintype.card A : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let P := fun a => ∏ j, w j (F a j)
  let L := fun a j => -Real.log (w j (F a j))
  have hpoint (a : A) : Real.log n - ∑ j, L a j ≤ n * P a - 1 := by
    have hpa : 0 < P a := prod_pos fun j _ => hp a j
    have h := Real.log_le_sub_one_of_pos (mul_pos hn hpa)
    rw [Real.log_mul hn.ne' hpa.ne'] at h
    have hlog : Real.log (P a) = ∑ j, Real.log (w j (F a j)) :=
      Real.log_prod _ _ fun j _ => (hp a j).ne'
    rw [hlog] at h
    simpa only [L, sum_neg_distrib, sub_neg_eq_add] using h
  have htot : n * Real.log n - ∑ a, ∑ j, L a j ≤ 0 := by
    calc
      _ = ∑ a, (Real.log n - ∑ j, L a j) := by
        rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ∑ a, (n * P a - 1) := sum_le_sum fun a _ => hpoint a
      _ = n * ∑ a, P a - n := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one]
      _ ≤ 0 := sub_nonpos.mpr (mul_le_of_le_one_right hn.le (mass_le_one F w hw ht hi))
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ ∑ a, ∑ j, L a j := sub_nonpos.mp htot
    _ = ∑ j, ∑ a, L a j := sum_comm
    _ ≤ ∑ j, n * loss j := sum_le_sum fun j _ => hl j
    _ = n * ∑ j, loss j := (mul_sum _ _ _).symm

/-- If the sum of upper bounds for the mean column costs is strictly
less than the log number of inputs then some two inputs collide. -/
theorem weighted_collision (F : A → ∀ j, B j) (w : ∀ j, B j → ℝ)
    (loss : Q → ℝ) (hw : ∀ j b, 0 ≤ w j b) (ht : ∀ j, ∑ b, w j b ≤ 1)
    (hp : ∀ a j, 0 < w j (F a j))
    (hl : ∀ j, ∑ a, -Real.log (w j (F a j)) ≤ (Fintype.card A : ℝ) * loss j)
    (h : ∑ j, loss j < Real.log (Fintype.card A)) :
    ∃ x y : A, x ≠ y ∧ F x = F y := by
  classical
  by_contra hn
  have hi : Function.Injective F := fun x y e => by
    by_contra hxy
    exact hn ⟨x, y, hxy, e⟩
  exact h.not_ge (log_card_le_loss F w loss hw ht hp hl hi)

/-- Upper rounding for the log cost of a uniform distribution. -/
theorem log_uniform_le {m c : ℕ} (hm : 0 < m) (h : m ^ 256 ≤ 2 ^ c) :
    Real.log (m : ℝ) ≤ (c : ℝ) * Real.log 2 / 256 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h' : (m : ℝ) ^ 256 ≤ 2 ^ c := by exact_mod_cast h
  have e := Real.log_le_log (pow_pos hm' _) h'
  rw [Real.log_pow, Real.log_pow] at e
  push_cast at e
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr (by rwa [mul_comm])

/-- Upper rounding for the net cost of a selected group. -/
theorem log_group_le {m d c : ℕ} (hm : 0 < m) (h : 2 ^ (256 * d) ≤ 2 ^ c * m ^ 256) :
    (d : ℝ) * Real.log 2 - Real.log (m : ℝ) ≤ (c : ℝ) * Real.log 2 / 256 := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have h' : (2 : ℝ) ^ (256 * d) ≤ 2 ^ c * (m : ℝ) ^ 256 := by exact_mod_cast h
  have e := Real.log_le_log (by positivity) h'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow, Real.log_pow] at e
  push_cast at e
  linarith

/-- A lower bound on the logarithm of a positive integer from its bit length. -/
theorem log2_floor_le (m : ℕ) (hm : 0 < m) :
    (Nat.log2 (m ^ 256) : ℝ) * Real.log 2 ≤ 256 * Real.log (m : ℝ) := by
  have h : (2 : ℝ) ^ (Nat.log2 (m ^ 256)) ≤ (m : ℝ) ^ 256 := by
    exact_mod_cast Nat.log2_self_le (pow_pos hm 256).ne'
  have e := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at e
  push_cast at e
  exact e

/-- The integer test for the mean cost of a binomial column.
No numerical approximation to a real logarithm is required. -/
theorem binomLoss_bound (d c : ℕ)
    (h : 256 * d * 2 ^ d ≤ c * 2 ^ d + ∑ j : Fin (d+1),
      (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256)) :
    ∑ j : Fin (d+1), (↑(d.choose j.val) / (2 : ℝ) ^ d) *
      (-Real.log (↑(d.choose j.val) / (2 : ℝ) ^ d)) ≤ (c : ℝ) * Real.log 2 / 256 := by
  let b := fun j : Fin (d+1) => (d.choose j.val : ℝ)
  let l := fun j : Fin (d+1) => (Nat.log2 ((d.choose j.val) ^ 256) : ℝ)
  let u := (2 : ℝ) ^ d
  have hu : 0 < u := by unfold u; positivity
  have logu : Real.log u = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
  have hsum : ∑ j, b j = u := by
    have e : ∑ j : Fin (d+1), d.choose j.val = 2 ^ d := by
      rw [Fin.sum_univ_eq_sum_range (fun j => d.choose j), Nat.sum_range_choose]
    unfold b u
    exact_mod_cast e
  have hcast : 256 * (d : ℝ) * u ≤ (c : ℝ) * u + ∑ j, b j * l j := by
    unfold b l u
    exact_mod_cast h
  have hpoint (j : Fin (d+1)) :
      b j / u * (-Real.log (b j / u)) * 256 * u ≤
      (256 * (d : ℝ) * b j - b j * l j) * Real.log 2 := by
    have hb : 0 < b j := Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))
    have e : l j * Real.log 2 ≤ 256 * Real.log (b j) :=
      log2_floor_le _ (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))
    rw [Real.log_div hb.ne' hu.ne', logu]
    calc
      _ = b j * (- (Real.log (b j) - (d : ℝ) * Real.log 2)) * 256 := by
        field_simp
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left e hb.le]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
  apply le_of_mul_le_mul_right _ hu
  rw [sum_mul, sum_mul]
  calc
    _ ≤ ∑ j, (256 * (d : ℝ) * b j - b j * l j) * Real.log 2 :=
      sum_le_sum fun j _ => hpoint j
    _ = (256 * (d : ℝ) * u - ∑ j, b j * l j) * Real.log 2 := by
      rw [← sum_mul, sum_sub_distrib, ← mul_sum, hsum]
    _ ≤ ((c : ℝ) * u) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hcast)
        (Real.log_nonneg (by norm_num))
    _ = (c : ℝ) * Real.log 2 * u := by ring

end Sigma4
