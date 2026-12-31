import S4Lean.Interactions
import S4Lean.RootSums
import S4Lean.Mass

/-!
# A moment estimate for products of common factors

A recursive overcount allows a list of K arbitrary positive divisors,
one at a time, provided their product divides n. At each step we may also
skip the choice. The sum of reciprocal weights therefore grows by at most
one plus the weighted sum for a single choice.
-/

noncomputable section
namespace Sigma4
open Finset
open scoped Classical

private def overcount (X : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0, n => (n:ℝ)⁻¹
  | k+1, n => overcount X f k n +
      ∑ p ∈ Icc 1 X, if p ∣ n then (f p : ℝ) / p * overcount X f k (n/p) else 0

private theorem overcount_nonneg (X : ℕ) (f : ℕ → ℕ) (k n : ℕ) :
    0 ≤ overcount X f k n := by
  induction k generalizing n with
  | zero => rw [overcount]; positivity
  | succ k ih =>
    rw [overcount]
    refine add_nonneg (ih n) (sum_nonneg fun i _ => ?_)
    split
    · exact mul_nonneg (by positivity) (ih _)
    · exact le_rfl

private theorem overcount_le (X : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    ∑ n ∈ Icc 1 X, overcount X f k n ≤
      harm X * (1 + ∑ p ∈ Icc 1 X, (f p:ℝ) / p)^k := by
  let I := Icc 1 X
  induction k with
  | zero =>
    simp only [overcount, pow_zero, mul_one, harm]
    exact le_add_of_nonneg_left zero_le_one
  | succ k ih =>
    let g := overcount X f k
    let S := ∑ n ∈ I, g n
    let A := ∑ p ∈ I, (f p:ℝ) / p
    have ha : 0 ≤ A := sum_nonneg fun _ _ => by positivity
    have hshift (p : ℕ) (hp : p ∈ I) :
        (∑ n ∈ I, if p ∣ n then (f p:ℝ)/p * g (n/p) else 0) ≤ (f p:ℝ)/p * S := by
      have hp' : 0 < p := (mem_Icc.mp hp).1
      let s := I.filter (fun n => p ∣ n)
      have hsub : s.image (fun n => n/p) ⊆ I := by
        intro t ht
        obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
        obtain ⟨hni,hpn⟩ := mem_filter.mp hn
        obtain ⟨hl,hu⟩ := mem_Icc.mp hni
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hpn) hp', (Nat.div_le_self _ _).trans hu⟩
      have hi : Set.InjOn (fun n => n/p) ↑s := by
        intro m hm n hn he
        exact (Nat.div_mul_cancel (mem_filter.mp hm).2).symm.trans
          ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hn).2))
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (f := g) (fun t _ _ => overcount_nonneg X f k t)
      rw [sum_image hi] at hle
      rw [← sum_filter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    simp only [overcount]
    rw [sum_add_distrib, sum_comm (s := Icc 1 X) (t := Icc 1 X)]
    calc
      _ ≤ S + ∑ p ∈ I, (f p:ℝ)/p * S := add_le_add le_rfl (sum_le_sum hshift)
      _ = (1 + A) * S := by rw [← sum_mul]; unfold A; ring
      _ ≤ (1 + A) * (harm X * (1 + A)^k) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = _ := by change _ = harm X * (1 + A)^(k+1); ring

private theorem product_le_overcount (X : ℕ) (f : ℕ → ℕ) (k n : ℕ)
    (s : Finset ℕ) (hn : n ∈ Icc 1 X) (hcard : s.card ≤ k) (hprod : (∏ p ∈ s, p) ∣ n) :
    ((∏ p ∈ s, f p : ℕ) : ℝ) / n ≤ overcount X f k n := by
  induction k generalizing s n with
  | zero =>
    have hs : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [hs, overcount, one_div]
  | succ k ih =>
    rw [overcount]
    have ht : ∀ p ∈ Icc 1 X, 0 ≤
        if p ∣ n then (f p : ℝ) / p * overcount X f k (n/p) else 0 :=
      fun p _ => by
        split
        · exact mul_nonneg (by positivity) (overcount_nonneg _ _ _ _)
        · exact le_rfl
    rcases s.eq_empty_or_nonempty with he|⟨p,hp⟩
    · exact (ih n s hn (by simp [he]) hprod).trans (le_add_of_nonneg_right (sum_nonneg ht))
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    have hpn := (dvd_prod_of_mem (fun i => i) hp).trans hprod
    have hpp := Nat.pos_of_dvd_of_pos hpn hl
    have hle := Nat.le_of_dvd hl hpn
    have hin : p ∈ Icc 1 X := mem_Icc.mpr ⟨hpp, hle.trans hu⟩
    have hnin : n/p ∈ Icc 1 X :=
      mem_Icc.mpr ⟨Nat.div_pos hle hpp,(Nat.div_le_self _ _).trans hu⟩
    have hc : (s.erase p).card ≤ k := by rw [card_erase_of_mem hp]; omega
    have hd : (∏ q ∈ s.erase p, q) ∣ n/p := by
      rw [Nat.dvd_div_iff_mul_dvd hpn]
      exact (mul_prod_erase s (fun i => i) hp).dvd.trans hprod
    have hs := single_le_sum ht hin
    rw [if_pos hpn] at hs
    refine le_trans ?_ (hs.trans (le_add_of_nonneg_left (overcount_nonneg _ _ _ _)))
    have hmul := mul_le_mul_of_nonneg_left (ih (n/p) (s.erase p) hnin hc hd)
      (show 0 ≤ (f p:ℝ) / p by positivity)
    rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, mul_prod_erase s f hp,
      Nat.mul_div_cancel' hpn] at hmul
    exact hmul

/-- The exceptional mass for a single fixed p. -/
private theorem single_interaction (X K V G p : ℕ) (hG : 0 < G) (hp : 0 < p)
    (hv : (p^4+1).divisors.card ≤ V) :
    mass X (fun n => (singles n).card ≤ K ∧ p*G < interaction (p^4+1) n) ≤
      (harm X * (1 + 16 * harm X * (V:ℝ)^3)^K / G) * (p:ℝ)⁻¹ := by
  let y := p^4+1
  let f (j : ℕ) := min j (y.gcd (j^4+1))
  let P (n : ℕ) := (singles n).card ≤ K ∧ p*G < interaction y n
  letI : DecidablePred P := fun a => Classical.propDecidable (P a)
  have hG' : 0 < (G:ℝ) := Nat.cast_pos.mpr hG
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  have hH : 0 ≤ harm X := zero_le_one.trans (harm_ge X)
  have hs : (∑ j ∈ Icc 1 X, (f j : ℝ)/j) ≤ 16 * harm X * (V:ℝ)^3 := by
    refine (gcd_sum X y (Nat.succ_pos _)).trans ?_
    change 16 * harm X * (y.divisors.card:ℝ)^3 ≤ _
    have h : (y.divisors.card:ℝ) ≤ V := by exact_mod_cast hv
    gcongr
  rw [← div_eq_mul_inv,div_div,le_div_iff₀ (mul_pos hG' hp')]
  calc
    mass X P * ((G:ℝ) * p) ≤
        ∑ n ∈ (Icc 1 X).filter P, overcount X f K n := by
      rw [mass,sum_mul]
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hin,hk,hgt⟩ := mem_filter.mp hn
      have hle : (G:ℝ)*p ≤ ↑(∏ i ∈ singles n, f i) := by
        rw [mul_comm]
        exact_mod_cast hgt.le
      rw [mul_comm,← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right hle (by positivity)).trans
        (product_le_overcount X f K _ _ hin hk (singles_dvd n))
    _ ≤ ∑ n ∈ Icc 1 X, overcount X f K n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => overcount_nonneg _ _ _ _)
    _ ≤ _ := by
      apply (overcount_le X f K).trans
      have hn : 0 ≤ ∑ j ∈ Icc 1 X, (f j : ℝ)/j := sum_nonneg fun _ _ => by positivity
      gcongr

theorem interaction_bad (X K V G : ℕ) (hG : 0 < G) :
    mass X (fun n => (singles n).card ≤ K ∧ ∃ p ∈ Icc 1 X,
      (p^4+1).divisors.card ≤ V ∧ p*G < interaction (p^4+1) n) ≤
        harm X ^ 2 * (1 + 16 * harm X * (V:ℝ)^3)^K / G := by
  let s := (Icc 1 X).filter fun p => (p^4+1).divisors.card ≤ V
  let R (p n : ℕ) := (singles n).card ≤ K ∧ p*G < interaction (p^4+1) n
  let B := harm X * (1 + 16 * harm X * (V:ℝ)^3)^K / G
  have hH : 0 ≤ harm X := zero_le_one.trans (harm_ge X)
  have hb : 0 ≤ B := by unfold B; positivity
  calc
    _ ≤ mass X (fun n => ∃ p ∈ s, R p n) := by
      apply mass_mono le_rfl
      rintro n _ _ ⟨hk,p,hp,hv,hi⟩
      exact ⟨p,mem_filter.mpr ⟨hp,hv⟩,hk,hi⟩
    _ ≤ ∑ p ∈ s, mass X (R p) := mass_ex X s R
    _ ≤ ∑ p ∈ s, B * (p:ℝ)⁻¹ := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hpi,hv⟩ := mem_filter.mp hp
      exact single_interaction X K V G p hG (mem_Icc.mp hpi).1 hv
    _ ≤ B * harm X := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hb
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
        (le_add_of_nonneg_left zero_le_one)
    _ = _ := by unfold B; ring

end Sigma4
