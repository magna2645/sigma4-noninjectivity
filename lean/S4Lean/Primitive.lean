import S4Lean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Primitive reduction and bounded collision partners

Choose a reduction with least first argument. A further common unitary
divisor could be absorbed into the multiplier, contradicting minimality.
This gives the description of non-unique inputs needed for truncation.
-/

namespace Sigma4
open Finset

theorem sigma4_mul {a b : ℕ} (h : a.Coprime b) :
    sigma4 (a*b) = sigma4 a * sigma4 b :=
  ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

theorem pow_four_le_sigma4 (n : ℕ) : n^4 ≤ sigma4 n := by
  by_cases hn : n = 0
  · simp [hn]
  exact single_le_sum (s := n.divisors) (f := fun d => d^4) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

theorem sigma4_pos {n : ℕ} (h : 0 < n) : 0 < sigma4 n :=
  (pow_pos h 4).trans_le (pow_four_le_sigma4 n)

/-- Majorize the complementary divisor's fourth power by a telescoping difference. -/
private theorem telescoping_bound {n k : ℕ} (hk : 0 < k) (hd : k ∣ n) :
    (↑(n / k) : ℝ)^4 ≤ 2*(n : ℝ)^4 / k - 2*(n : ℝ)^4 / ((k:ℝ)+1) := by
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) := by positivity
  have he : (↑(n / k) : ℝ) = n / (k : ℝ) :=
    (eq_div_iff hpos.ne').mpr (by exact_mod_cast Nat.div_mul_cancel hd)
  have hend : (k : ℝ) + 1 ≤ 2 * (k : ℝ)^3 := by
    have hh : (k : ℝ) ≤ (k : ℝ)^3 := le_self_pow₀ hk' (by decide)
    linarith
  rw [he, div_pow]
  calc
    _ ≤ 2*(n:ℝ)^4 / ((k:ℝ) * (k+1 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left hend
        (show 0 ≤ (n:ℝ)^4 * k by positivity) using 1 <;> ring
    _ = _ := by field_simp; ring

theorem sigma4_le_two_mul (n : ℕ) : sigma4 n ≤ 2*n^4 := by
  by_cases hn : n = 0
  · simp [hn, sigma4]
  let g (k : ℕ) : ℝ := 2*(n:ℝ)^4/k
  have hs : n.divisors ⊆ Ico 1 (n+1) := by
    intro k hk
    rw [Nat.mem_divisors] at hk
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hn),
      Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hk.1)⟩
  have h : (sigma4 n : ℝ) ≤ 2*(n:ℝ)^4 := by
    calc
      _ = ∑ k ∈ n.divisors, (↑(n/k) : ℝ)^4 := by
        unfold sigma4
        rw [← Nat.sum_div_divisors n (fun d => d ^ 4)]
        simp only [Nat.cast_sum, Nat.cast_pow]
      _ ≤ ∑ k ∈ n.divisors, (g k - g (k+1)) := by
        refine sum_le_sum fun k hk => ?_
        simpa only [g, Nat.cast_add, Nat.cast_one] using
          telescoping_bound (mem_Ico.mp (hs hk)).1 (Nat.mem_divisors.mp hk).1
      _ ≤ ∑ k ∈ Ico 1 (n+1), (g k - g (k+1)) := by
        refine sum_le_sum_of_subset_of_nonneg hs fun k hk _ => sub_nonneg.mpr ?_
        have hk' : 0 < k := (mem_Ico.mp hk).1
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by exact_mod_cast Nat.le_succ k)
      _ = g 1 - g (n+1) := by
        have hi := Finset.sum_Ico_sub g (show 1 ≤ n+1 by omega)
        simpa only [← Finset.sum_neg_distrib, neg_sub] using congrArg Neg.neg hi
      _ ≤ 2*(n:ℝ)^4 := by
        have hgn : 0 ≤ g (n+1) := by unfold g; positivity
        simpa [g] using sub_le_self (g 1) hgn
  exact_mod_cast h

theorem lt_two_mul_of_sigma4_eq {a b : ℕ} (ha : 0 < a) (he : sigma4 a = sigma4 b) :
    b < 2*a := by
  by_contra! h
  have hle := (Nat.pow_le_pow_left h 4).trans (pow_four_le_sigma4 b)
  rw [← he, mul_pow] at hle
  have hh := hle.trans (sigma4_le_two_mul a)
  have hpos := pow_pos ha 4
  omega

theorem Primitive.bound {a b : ℕ} (h : Primitive a b) : b < 2*a :=
  lt_two_mul_of_sigma4_eq h.left_pos h.eq

theorem not_endpoint_one : ¬ endpoint 1 := by
  rintro ⟨b,hb⟩
  have hb' := hb.bound
  have hb0 := hb.right_pos
  exact hb.ne (by omega)

theorem exists_primitive {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hne : n ≠ m) (he : sigma4 n = sigma4 m) :
    ∃ a b k : ℕ, Primitive a b ∧ n = a*k ∧ m = b*k ∧ k.Coprime (a*b) := by
  classical
  let P (a : ℕ) := ∃ b k : ℕ, n = a*k ∧ m = b*k ∧ k.Coprime (a*b)
  have hP : ∃ a, P a := ⟨n,m,1,by simp⟩
  let a := Nat.find hP
  obtain ⟨b,k,hna,hmb,hc⟩ : P a := Nat.find_spec hP
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; simp [h] at hna; omega)
  have hb : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hmb; omega)
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hna; omega)
  refine ⟨a,b,k,⟨ha,hb,?_,?_,?_⟩,hna,hmb,hc⟩
  · exact fun hab => hne (by rw [hna, hmb, hab])
  · obtain ⟨hka,hkb⟩ := Nat.coprime_mul_iff_right.mp hc
    rw [hna,hmb,sigma4_mul hka.symm,sigma4_mul hkb.symm] at he
    exact Nat.mul_right_cancel (sigma4_pos hk) he
  · intro t u v hau hbv ht
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hau; omega)
    have ht' : 0 < t := Nat.pos_of_ne_zero (by intro h; simp [h] at hau; omega)
    have hm' : P u := by
      refine ⟨v,t*k,by rw [hna,hau,mul_assoc],by rw [hmb,hbv,mul_assoc],
        ht.mul_left (hc.of_dvd_right ?_)⟩
      rw [hau, hbv]
      exact Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    have hle : a ≤ u := Nat.find_min' hP hm'
    rw [hau] at hle
    have ht1 : t ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hle) hu
    omega

theorem Primitive.not_unique {a b k : ℕ} (h : Primitive a b)
    (hc : k.Coprime (a*b)) : ¬ uniqueAt (a*k) := by
  intro hU
  obtain ⟨hka,hkb⟩ := Nat.coprime_mul_iff_right.mp hc
  have hk : 0 < k := Nat.pos_of_ne_zero (by
    intro he
    have := hU.1
    simp [he] at this)
  have he : sigma4 (b*k) = sigma4 (a*k) := by
    rw [sigma4_mul hkb.symm,sigma4_mul hka.symm,h.eq]
  exact h.ne (Nat.mul_right_cancel hk (hU.2 _ (Nat.mul_pos h.right_pos hk) he).symm)

theorem not_unique_iff {n : ℕ} (hn : 0 < n) :
    ¬ uniqueAt n ↔ ∃ a b k : ℕ, Primitive a b ∧ n = a*k ∧ k.Coprime (a*b) := by
  constructor
  · intro h
    unfold uniqueAt at h
    simp only [hn, true_and] at h
    push_neg at h
    obtain ⟨m,hm,he,hne⟩ := h
    obtain ⟨a,b,k,hp,hna,_,hc⟩ := exists_primitive hn hm hne.symm he.symm
    exact ⟨a,b,k,hp,hna,hc⟩
  · rintro ⟨a,b,k,hp,rfl,hc⟩
    exact hp.not_unique hc

end Sigma4
