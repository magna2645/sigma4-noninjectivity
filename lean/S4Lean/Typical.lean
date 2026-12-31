import S4Lean.Plan
import S4Lean.Peel
import S4Lean.RootSums

/-!
# Typical inputs and control of the common image

Exclude inputs with many divisors or a large core. On the first side
also exclude multiples of j where j⁴+1 has many small divisors.
The complement then has a uniform bound on the divisor count of σ₄.
-/

namespace Sigma4
open Finset

def roughBad (T n : ℕ) : Prop := T < n.divisors.card ∨ T^3 < corePart n

def localBad (T p : ℕ) : Prop := T < ((p^4+1).divisors.filter (fun d => d ≤ p)).card

def initialBad (T n : ℕ) : Prop := roughBad T n ∨ ∃ p : ℕ, p ∣ n ∧ localBad T p

theorem rough_mass (X T : ℕ) (ht : 0 < T) :
    mass X (roughBad T) ≤ 2 * harm X ^ 2 / T := by
  have hd : mass X (fun n => T < n.divisors.card) ≤ harm X ^ 2 / T := by
    rw [le_div_iff₀ (by positivity : 0 < (T:ℝ)), mul_comm]
    have hmm := mass_markov X (fun n => T < n.divisors.card)
      (fun n => (n.divisors.card : ℝ)) T (fun _ _ => by positivity)
      (fun _ _ h => Nat.cast_le.mpr h.le)
    apply (hmm.trans (tau_reciprocal X)).trans
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left zero_le_one) 2
  have hs : mass X (fun n => T^3 < corePart n) ≤ harm X / T := by
    refine le_trans ?_ (mass_square X T ht)
    apply mass_mono le_rfl
    intro n hn _ h
    obtain ⟨d,hdiv,hcore⟩ := square_core n hn
    refine ⟨d,?_,hdiv⟩
    by_contra! hle
    exact h.not_ge (hcore.trans (Nat.pow_le_pow_left hle 3))
  apply (mass_or X (fun n => T < n.divisors.card) (fun n => T^3 < corePart n)).trans
  apply (add_le_add hd hs).trans
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hH := harm_ge X
  nlinarith

theorem initial_mass (X T : ℕ) (ht : 0 < T) :
    mass X (initialBad T) ≤ 2*harm X ^ 2 / T + 16*harm X ^ 6 / T := by
  have hp : mass X (localBad T) ≤ 16*harm X ^ 5 / T := by
    rw [le_div_iff₀ (by positivity : 0 < (T:ℝ)), mul_comm]
    exact (mass_markov X (localBad T)
      (fun j => (((j^4+1).divisors.filter (fun d => d ≤ j)).card : ℝ)) T
      (fun _ _ => by positivity)
      (fun _ _ h => Nat.cast_le.mpr (Nat.le_of_lt h))).trans (small_sum X)
  apply (mass_or X (roughBad T) (fun n => ∃ p : ℕ, p ∣ n ∧ localBad T p)).trans
  refine add_le_add (rough_mass X T ht) ((mass_multiples X (localBad T)).trans ?_)
  apply (mul_le_mul_of_nonneg_left hp (zero_le_one.trans (harm_ge X))).trans
  exact le_of_eq (by ring)

theorem not_rough {X K n : ℕ} (hn : 0 < n) (hb : ¬ roughBad X n) (h : X ≤ 2^K) :
    corePart n ≤ X^3 ∧ (singles n).card ≤ K := by
  obtain ⟨ha,hc⟩ := not_or.mp hb
  refine ⟨le_of_not_gt hc, ?_⟩
  have he := (singles_card n hn).trans ((le_of_not_gt ha).trans h)
  by_contra! h'
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h').not_ge he

theorem tau_dvd_le {x y : ℕ} (hy : 0 < y) (h : x ∣ y) :
    x.divisors.card ≤ y.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hy.ne' h)

private theorem tau_prod (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ s, f i).divisors.card ≤ ∏ i ∈ s, (f i).divisors.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx]
    exact (tau_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem image_tau (b : Plan) {n : ℕ} (hn : 0 < n) (hg : ¬ initialBad b.T n) :
    (sigma4 n).divisors.card ≤ b.V := by
  obtain ⟨hr, hl⟩ := not_or.mp hg
  obtain ⟨hc,hj⟩ := not_rough hn hr b.TJ
  have hc' : (sigma4 (corePart n)).divisors.card ≤ b.T^13 := by
    calc
      _ ≤ _ := Nat.card_divisors_le_self _
      _ ≤ _ := sigma4_le_two_mul _
      _ ≤ b.T*(b.T^3)^4 := Nat.mul_le_mul ((show 2 ≤ 32 by decide).trans b.small)
        (Nat.pow_le_pow_left hc 4)
      _ = _ := by ring
  have hp (p : ℕ) (h : p ∈ singles n) : (p^4+1).divisors.card ≤ b.T^6 := by
    have h1 : ((p^4+1).divisors.filter (fun d => d ≤ p)).card ≤ b.T :=
      le_of_not_gt (fun h2 => hl ⟨p,single_dvd h,h2⟩)
    apply (many_small_five p (single_prime h).pos).trans
    rw [show b.T^6 = b.T * b.T^5 by ring]
    exact Nat.mul_le_mul b.small (Nat.pow_le_pow_left h1 _)
  rw [sigma_peel n hn]
  calc
    _ ≤ _ := tau_mul_le _ _
    _ ≤ b.T^13 * (∏ p ∈ singles n, (p^4+1).divisors.card) :=
      Nat.mul_le_mul hc' (tau_prod _ (fun p => p^4+1))
    _ ≤ b.T^13 * (∏ _p ∈ singles n, b.T^6) :=
      Nat.mul_le_mul_left _ (prod_le_prod (f := fun p => (p^4+1).divisors.card) (fun _ _ => Nat.zero_le _) hp)
    _ ≤ b.T^(13+6*b.J) := by
      rw [prod_const,pow_add,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (pow_pos b.hT _) hj)
    _ ≤ b.V := b.VC

end Sigma4
