import S4Lean.Peel

/-!
# Reciprocal sum of prime inputs with a near-complete common factor

For fixed small cofactors u, v, compare two solutions using their
cross-products. If the first primes are within a factor of two, the
difference between the fourth powers is smaller than the gap between
consecutive fourth powers. Distinct reduced fractions exclude equality.
-/

namespace Sigma4

open Finset
open scoped Classical

private theorem fourth_gap {x y : ℕ} (hne : x ≠ y) :
    x^4 + x^3 ≤ y^4 ∨ y^4 + x^3 ≤ x^4 := by
  rcases lt_or_gt_of_ne hne with h | h
  · left
    calc
      _ = x^3 * (x+1) := by ring
      _ ≤ y^3*y := Nat.mul_le_mul (Nat.pow_le_pow_left h.le 3) h
      _ = _ := by ring
  · right
    calc
      _ ≤ x^3*y + x^3 := Nat.add_le_add_right
        (by rw [pow_succ]; exact Nat.mul_le_mul_right y (Nat.pow_le_pow_left h.le 3)) _
      _ = x^3*(y+1) := by ring
      _ ≤ x^3*x := Nat.mul_le_mul_left _ h
      _ = _ := by ring

private theorem ratio_bound {p q u v C : ℕ} (hc : 2 ≤ C) (hqp : 0 < q)
    (hu : u ≤ C) (hv : 0 < v) (h : (p^4+1)*v=(q^4+1)*u) : p ≤ C*q := by
  have hq : 1 ≤ q^4 := pow_pos hqp 4
  have hc' : 2*C ≤ C^4 := by
    calc
      _ ≤ C*C := Nat.mul_le_mul_right C hc
      _ = C^2 := (sq _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hh : p^4 ≤ (C*q)^4 := by
    calc
      p^4 ≤ p^4 + 1 := Nat.le_succ _
      _ ≤ (p^4+1)*v := Nat.le_mul_of_pos_right _ hv
      _ = (q^4+1)*u := h
      _ ≤ (2*q^4)*C := Nat.mul_le_mul (by omega) hu
      _ = (2*C)*q^4 := by ring
      _ ≤ C^4*q^4 := Nat.mul_le_mul_right _ hc'
      _ = _ := (mul_pow _ _ _).symm
  by_contra! hp
  exact (Nat.pow_lt_pow_left hp (by decide : 4 ≠ 0)).not_ge hh

private theorem gap_large {C p q r : ℕ} (hc : 2 ≤ C) (hCp : C^10 < p)
    (hp : p ≤ C*q) (hr : 0 < r) (hpr : r ≤ 2*p) :
    2*(r^4*C) < (r*q)^3 := by
  have hc' : 0 < C := by omega
  have hp' : 0 < p := by omega
  have hp2 : 4*C^4 < p^2 := by
    have h4 : 4 ≤ C^2 := Nat.pow_le_pow_left hc 2
    calc
      _ ≤ C^2 * C^4 := Nat.mul_le_mul_right _ h4
      _ = C^6 := by ring
      _ ≤ C^10 := Nat.pow_le_pow_right hc' (by decide)
      _ < p := hCp
      _ ≤ _ := by simpa only [pow_one] using Nat.pow_le_pow_right hp' (show 1 ≤ 2 by decide)
  have hq : 2*r*C < q^3 := by
    refine Nat.lt_of_mul_lt_mul_left (a := C^3) ?_
    calc
      _ ≤ C^3 * (2*(2*p)*C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ hpr))
      _ = (4*C^4)*p := by ring
      _ < p^2*p := Nat.mul_lt_mul_of_pos_right hp2 hp'
      _ = p^3 := by ring
      _ ≤ (C*q)^3 := Nat.pow_le_pow_left hp 3
      _ = _ := mul_pow _ _ _
  rw [mul_pow, show 2*(r^4*C) = r^3*(2*r*C) by ring]
  exact Nat.mul_lt_mul_of_pos_left hq (pow_pos hr 3)

private theorem interval_gap {C p q r s u v : ℕ}
    (hc : 2 ≤ C) (hCp : C^10 < p) (hpp : p.Prime) (hqp : q.Prime)
    (hrp : r.Prime) (hpq : p ≠ q) (hu : 0 < u) (huC : u ≤ C)
    (hv : 0 < v) (hvC : v ≤ C)
    (h : (p^4+1)*v = (q^4+1)*u) (h' : (r^4+1)*v = (s^4+1)*u)
    (hpr : p < r) : 2*p ≤ r := by
  by_contra! hr
  have hneq : r*q ≠ p*s := by
    intro he
    have hd : p ∣ r*q := he.symm ▸ Nat.dvd_mul_right p s
    rcases hpp.dvd_mul.mp hd with hd | hd
    · exact hpr.ne ((Nat.prime_dvd_prime_iff_eq hpp hrp).mp hd)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd)
  have hgap := gap_large hc hCp (ratio_bound hc hqp.pos huC hv h) hrp.pos hr.le
  have hgap' := hgap.trans_le (Nat.le_mul_of_pos_right _ hu)
  have hp4 := Nat.pow_le_pow_left hpr.le 4
  have h1 : (r*q)^4*u + (r^4*u + p^4*v) = (p*s)^4*u + (p^4*u + r^4*v) := by
    calc
      _ = r^4*((q^4+1)*u) + p^4*v := by ring
      _ = r^4*((p^4+1)*v) + p^4*v := by rw [h]
      _ = p^4*((r^4+1)*v) + r^4*v := by ring
      _ = p^4*((s^4+1)*u) + r^4*v := by rw [h']
      _ = _ := by ring
  have h2 := Nat.mul_le_mul hp4 huC
  have h3 := Nat.mul_le_mul hp4 hvC
  have h4 := Nat.mul_le_mul_left (r^4) huC
  have h5 := Nat.mul_le_mul_left (r^4) hvC
  rcases fourth_gap hneq with hd | hd
  · have hh := Nat.mul_le_mul_right u hd
    rw [add_mul] at hh
    omega
  · have hh := Nat.mul_le_mul_right u hd
    rw [add_mul] at hh
    omega

private theorem sum_lacunary (S : Finset ℕ)
    (gap : ∀ p ∈ S, ∀ r ∈ S, p < r → 2*p ≤ r)
    (P : ℕ) (hP : 0 < P) (low : ∀ p ∈ S, P ≤ p) :
    (∑ p ∈ S, (p : ℝ)⁻¹) ≤ 2/(P:ℝ) := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | h
    · rw [he, sum_empty]
      positivity
    let a := S.min' h
    have ha : a ∈ S := S.min'_mem h
    have hpa := low a ha
    have ha0 := hP.trans_le hpa
    have hnext : (∑ p ∈ S.erase a, (p : ℝ)⁻¹) ≤ 2/(↑(2*a) : ℝ) := by
      apply ih (S.erase a) (erase_ssubset ha) _ _ (by omega)
      · intro p hp
        obtain ⟨hne, hp⟩ := mem_erase.mp hp
        exact gap a ha p hp (lt_of_le_of_ne (S.min'_le p hp) (Ne.symm hne))
      · exact fun p hp r hr => gap p (mem_erase.mp hp).2 r (mem_erase.mp hr).2
    rw [← add_sum_erase S (fun p => (p:ℝ)⁻¹) ha]
    calc
      _ ≤ (a:ℝ)⁻¹ + 2/(↑(2*a) : ℝ) := add_le_add_left hnext _
      _ = 2/(a:ℝ) := by push_cast; field_simp; ring
      _ ≤ 2/(P:ℝ) := div_le_div_of_nonneg_left (by norm_num)
        (by positivity) (by exact_mod_cast hpa)

private noncomputable def ratioSet (C X : ℕ) (r : ℕ × ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun p => C^10 < p ∧ p.Prime ∧ ∃ q : ℕ, q.Prime ∧
    p ≠ q ∧ (p^4+1)*r.2 = (q^4+1)*r.1

private theorem sum_ratioSet (C X : ℕ) (hc : 2 ≤ C) (r : ℕ × ℕ)
    (hr : r ∈ Icc 1 C ×ˢ Icc 1 C) :
    (∑ p ∈ ratioSet C X r, (p:ℝ)⁻¹) ≤ 2/(C:ℝ)^10 := by
  obtain ⟨hr1,hr2⟩ := mem_product.mp hr
  obtain ⟨hu,huC⟩ := mem_Icc.mp hr1
  obtain ⟨hv,hvC⟩ := mem_Icc.mp hr2
  have hc' : 0 < C := by omega
  rw [← Nat.cast_pow]
  refine sum_lacunary _ ?_ _ (by positivity) fun p hp => (mem_filter.mp hp).2.1.le
  intro p hp t ht hpt
  obtain ⟨_,hCp,hpp,q,hqp,hpq,h⟩ := mem_filter.mp hp
  obtain ⟨_,_,htp,s,_,_,h'⟩ := mem_filter.mp ht
  exact interval_gap hc hCp hpp hqp htp hpq hu huC hv hvC h h' hpt

private theorem cover_weight {α : Type*} (S : Finset ℕ) (R : Finset α)
    (T : α → Finset ℕ) (cover : ∀ p ∈ S, ∃ r ∈ R, p ∈ T r) :
    (∑ p ∈ S, (p:ℝ)⁻¹) ≤ ∑ r ∈ R, ∑ p ∈ T r, (p:ℝ)⁻¹ := by
  calc
    _ ≤ ∑ p ∈ S, ∑ r ∈ R, if p ∈ T r then (p:ℝ)⁻¹ else 0 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨r,hr,hT⟩ := cover p hp
      have hn : ∀ a ∈ R, 0 ≤ if p ∈ T a then (p:ℝ)⁻¹ else 0 :=
        fun a _ => by split <;> positivity
      simpa only [if_pos hT] using single_le_sum hn hr
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun r _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        (fun _ _ _ => by positivity)

theorem spacing (C X : ℕ) (hc : 2 ≤ C) :
    (∑ p ∈ (Icc 1 X).filter (near C), (p:ℝ)⁻¹) ≤ 2/(C:ℝ)^8 := by
  have hc' : 0 < C := by omega
  calc
    _ ≤ ∑ r ∈ Icc 1 C ×ˢ Icc 1 C, ∑ p ∈ ratioSet C X r, (p:ℝ)⁻¹ := by
      refine cover_weight _ _ _ fun p hp => ?_
      obtain ⟨hpX,hCp,hpp,q,u,v,hqp,hpq,hu,huC,hv,hvC,h⟩ := mem_filter.mp hp
      exact ⟨(u,v), mem_product.mpr ⟨mem_Icc.mpr ⟨hu,huC⟩,mem_Icc.mpr ⟨hv,hvC⟩⟩,
        mem_filter.mpr ⟨hpX,hCp,hpp,q,hqp,hpq,h⟩⟩
    _ ≤ ∑ _r ∈ Icc 1 C ×ˢ Icc 1 C, 2/(C:ℝ)^10 := sum_le_sum (sum_ratioSet C X hc)
    _ = _ := by
      rw [sum_const, card_product, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_mul]
      field_simp

end Sigma4
