import S4Lean.Roots
import S4Lean.Tau

/-!
# Weighted sums of quartic roots

For a fixed divisor d the weight min(j,d)/j is at most one on the
first block of length d and at most 1/k on the k-th later block.
-/

namespace Sigma4
open Finset
open scoped Classical

theorem weighted_quartic (X d : ℕ) (hd : 0 < d) :
    (∑ j ∈ Icc 1 X, if d ∣ j^4+1 then (↑(min j d) : ℝ) / j else 0) ≤
      4 * (1 + ∑ i ∈ Icc 1 X, (i:ℝ)⁻¹) * (d.divisors.card:ℝ)^2 := by
  let s := (Icc 1 X).filter (fun j => d ∣ j^4+1)
  let r := (range d).filter (fun j => d ∣ j^4+1)
  let t := insert 0 (Icc 1 X)
  let f (j : ℕ) := (↑(min j d) : ℝ) / j
  let w (k : ℕ) : ℝ := if k = 0 then 1 else (k:ℝ)⁻¹
  let q (j : ℕ) := j/d
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; split <;> positivity
  have hsum : ∑ k ∈ t, w k = 1 + ∑ k ∈ Icc 1 X, (k:ℝ)⁻¹ := by
    unfold t
    rw [sum_insert (by simp)]
    change 1 + _ = _
    congr 1
    refine sum_congr rfl fun i hi => ?_
    exact if_neg (Nat.ne_of_gt (mem_Icc.mp hi).1)
  have ht : ∀ j ∈ s, q j ∈ t := by
    intro j hj
    have h := (Nat.div_le_self j d).trans (mem_Icc.mp (mem_filter.mp hj).1).2
    exact mem_insert.mpr (or_iff_not_imp_left.mpr
      fun hn => mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn, h⟩)
  have hf : ∀ j ∈ s, f j ≤ w (q j) := by
    intro j hj
    have hjp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j from (mem_Icc.mp (mem_filter.mp hj).1).1)
    unfold f w
    split
    · rw [div_le_iff₀ hjp, one_mul]
      exact_mod_cast min_le_left j d
    next hk =>
      have hkp : (0 : ℝ) < q j := by exact_mod_cast Nat.pos_of_ne_zero hk
      rw [← one_div, div_le_div_iff₀ hjp hkp, one_mul]
      exact_mod_cast ((Nat.mul_le_mul_right (q j) (min_le_right j d)).trans (Nat.mul_div_le j d))
  have hcard (k : ℕ) : #(s.filter fun j => q j = k) ≤ #r := by
    refine card_le_card_of_injOn (fun j => j%d) ?_ ?_
    · intro j hj
      have hdiv := (mem_filter.mp (mem_filter.mp hj).1).2
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), Nat.modEq_zero_iff_dvd.mp
        ((((Nat.mod_modEq j d).pow 4).add_right 1).trans hdiv.modEq_zero_nat)⟩
    · intro x hx y hy hxy
      have he : x/d = y/d := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hh := Nat.mod_add_div x d
      change x%d = y%d at hxy
      rw [he,hxy,Nat.mod_add_div] at hh
      exact hh.symm
  rw [← sum_filter]
  change (∑ j ∈ s, f j) ≤ _
  rw [← sum_fiberwise_of_maps_to ht f]
  calc
    _ ≤ ∑ k ∈ t, (4 * (d.divisors.card:ℝ)^2) * w k := by
      refine sum_le_sum fun k _ => ?_
      have hb : ((s.filter fun j => q j = k).card : ℝ) ≤ 4 * (d.divisors.card:ℝ)^2 := by
        exact_mod_cast (hcard k).trans (quartic_residues d hd)
      calc
        _ ≤ ∑ _j ∈ s.filter (fun j => q j = k), w k := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hjs, hjk⟩ := mem_filter.mp hj
          exact hjk ▸ hf j hjs
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hb (hw k)
    _ = _ := by rw [← mul_sum, hsum]; ring

theorem gcd_sum (X y : ℕ) (hy : 0 < y) :
    (∑ j ∈ Icc 1 X, (↑(min j (Nat.gcd y (j^4+1))) : ℝ) / j) ≤
      16 * (1 + ∑ i ∈ Icc 1 X, (i:ℝ)⁻¹) * (y.divisors.card:ℝ)^3 := by
  let H := 1 + ∑ i ∈ Icc 1 X, (i:ℝ)⁻¹
  have hp : 0 ≤ H := add_nonneg zero_le_one (sum_nonneg fun _ _ => by positivity)
  let w (d j : ℕ) : ℝ := if d ∣ j^4+1 then (↑(min j d) : ℝ) / j else 0
  calc
    _ ≤ ∑ j ∈ Icc 1 X, ∑ d ∈ y.divisors, w d j := by
      refine sum_le_sum fun j _ => ?_
      let g := Nat.gcd y (j^4+1)
      have hg : g ∈ y.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hy.ne'⟩
      have h : w g j ≤ ∑ d ∈ y.divisors, w d j :=
        single_le_sum (f := fun d => w d j) (fun i _ => by simp only [w]; split <;> positivity) hg
      unfold w at h
      rw [if_pos (show g ∣ j^4+1 from Nat.gcd_dvd_right _ _)] at h
      exact h
    _ ≤ ∑ _d ∈ y.divisors, 16 * H * (y.divisors.card:ℝ)^2 := by
      rw [sum_comm]
      refine sum_le_sum fun d hd => ?_
      have hdy := (Nat.mem_divisors.mp hd).1
      have ht : (d.divisors.card:ℝ) ≤ y.divisors.card :=
        Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd hy.ne' hdy))
      apply (weighted_quartic X d (Nat.pos_of_dvd_of_pos hdy hy)).trans
      change 4 * H * (d.divisors.card:ℝ)^2 ≤ _
      gcongr
      norm_num
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold H; ring

private theorem divisors_sum_mul_le (X : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) * f n) ≤
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, f (a*b) := by
  let I := Icc 1 X
  let g (p : ℕ × ℕ) := p.1*p.2
  let s := (I ×ˢ I).filter fun p => g p ∈ I
  have hm : ∀ p ∈ s, g p ∈ I := fun p hp => (mem_filter.mp hp).2
  calc
    _ ≤ ∑ n ∈ I, ∑ p ∈ s with g p = n, f (g p) := by
      refine sum_le_sum fun n hn => ?_
      have hn' : 0 < n := (mem_Icc.mp hn).1
      have hnX := (mem_Icc.mp hn).2
      have hc : n.divisors.card ≤ #(s.filter fun p => g p = n) := by
        refine card_le_card_of_injOn (fun a => (a,n/a)) ?_ ?_
        · intro a ha
          have hd := (Nat.mem_divisors.mp ha).1
          have hap := Nat.pos_of_dvd_of_pos hd hn'
          have han := Nat.le_of_dvd hn' hd
          have hp : g (a,n/a) = n := Nat.mul_div_cancel' hd
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hp.symm ▸ hn⟩,hp⟩
          · exact mem_Icc.mpr ⟨hap,han.trans hnX⟩
          · exact mem_Icc.mpr ⟨Nat.div_pos han hap,(Nat.div_le_self n a).trans hnX⟩
        · exact fun _ _ _ _ h => congrArg Prod.fst h
      rw [sum_eq_card_nsmul (b := f n) (fun p hp => congrArg f (mem_filter.mp hp).2), nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (hf n)
    _ = ∑ p ∈ s, f (g p) := sum_fiberwise_of_maps_to hm (fun p => f (g p))
    _ ≤ ∑ p ∈ I ×ˢ I, f (g p) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf (g p))
    _ = _ := sum_product _ _ _

theorem tau_reciprocal (X : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) / n) ≤
      (∑ i ∈ Icc 1 X, (i:ℝ)⁻¹)^2 := by
  simp only [div_eq_mul_inv]
  apply (divisors_sum_mul_le X (fun n => (n:ℝ)⁻¹) (fun _ => by positivity)).trans
  rw [sq, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp [mul_comm]

theorem tau_square_reciprocal (X : ℕ) :
    (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ)^2 / n) ≤
      (∑ i ∈ Icc 1 X, (i:ℝ)⁻¹)^4 := by
  have h : 0 ≤ ∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) / n := sum_nonneg fun _ _ => by positivity
  calc
    _ = ∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) * ((n.divisors.card:ℝ) / n) := by
      refine sum_congr rfl fun _ _ => ?_
      rw [sq, mul_div_assoc]
    _ ≤ ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 X, ((a*b).divisors.card:ℝ) / ↑(a*b) :=
      divisors_sum_mul_le X (fun n => (n.divisors.card:ℝ) / n) (fun _ => by positivity)
    _ ≤ (∑ n ∈ Icc 1 X, (n.divisors.card:ℝ) / n)^2 := by
      rw [sq, sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [div_mul_div_comm,Nat.cast_mul]
      exact div_le_div_of_nonneg_right (by exact_mod_cast tau_mul_le i j) (by positivity)
    _ ≤ ((∑ i ∈ Icc 1 X, (i:ℝ)⁻¹)^2)^2 :=
      pow_le_pow_left₀ h (tau_reciprocal X) 2
    _ = _ := by rw [← pow_mul]

theorem small_sum (X : ℕ) :
    (∑ j ∈ Icc 1 X, (((j^4+1).divisors.filter (fun d => d ≤ j)).card : ℝ) / j) ≤
      16 * (1 + ∑ i ∈ Icc 1 X, (i:ℝ)⁻¹)^5 := by
  let H : ℝ := ∑ i ∈ Icc 1 X, (i:ℝ)⁻¹
  have hp : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  let w (d j : ℕ) : ℝ := if d ∣ j^4+1 then (↑(min j d) : ℝ) / j else 0
  calc
    _ ≤ ∑ j ∈ Icc 1 X, ∑ d ∈ Icc 1 X, w d j * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun j hj => ?_
      let s := (j^4+1).divisors.filter (fun d => d ≤ j)
      have hsub : s ⊆ Icc 1 X := by
        intro d hd
        obtain ⟨hm,hj'⟩ := mem_filter.mp hd
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hm).1 (Nat.succ_pos _),
          hj'.trans (mem_Icc.mp hj).2⟩
      calc
        _ = ∑ _d ∈ s, (j:ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]
        _ = ∑ d ∈ s, w d j * (d:ℝ)⁻¹ := by
          refine sum_congr rfl fun d hd => ?_
          obtain ⟨hm,hdj⟩ := mem_filter.mp hd
          have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp (hsub hd)).1)
          simp only [w, if_pos (Nat.mem_divisors.mp hm).1, min_eq_right hdj]
          rw [div_eq_mul_inv,mul_comm (d:ℝ),mul_assoc,mul_inv_cancel₀ hd0,mul_one]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => by simp only [w]; split <;> positivity)
    _ ≤ 4 * (1 + H) * ∑ d ∈ Icc 1 X, (d.divisors.card:ℝ)^2 / d := by
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun d hd => ?_
      rw [← sum_mul,div_eq_mul_inv,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (weighted_quartic X d (mem_Icc.mp hd).1) (by positivity)
    _ ≤ 4 * (1 + H) * H^4 := mul_le_mul_of_nonneg_left (tau_square_reciprocal X) (by positivity)
    _ ≤ 16 * (1 + H) * (1+H)^4 := by
      gcongr <;> linarith
    _ = _ := by change _ = 16 * (1 + H)^5; ring

end Sigma4
