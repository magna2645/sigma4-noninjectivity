import S4Lean.Basic

/-!
# Counting roots of the quartic congruence

Group square roots according to their gcd distance from a fixed root.
In each group the doubled roots coincide modulo the modulus, including
when the modulus is even. Two applications control fourth roots of −1.
-/

namespace Sigma4
open Finset

private theorem root_gcd_mul {d a x : ℕ} (hax : a ≤ x)
    (hx : a^2 ≡ x^2 [MOD d]) : d ∣ (x+a) * d.gcd (x-a) := by
  rw [← Nat.gcd_mul_left]
  refine Nat.dvd_gcd (dvd_mul_left _ _) ?_
  rw [← Nat.sq_sub_sq]
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hax 2)).mp hx

private theorem root_doubled {d a x y : ℕ} (ha : d.Coprime a)
    (hax : a ≤ x) (hay : a ≤ y)
    (hx : a^2 ≡ x^2 [MOD d]) (hy : a^2 ≡ y^2 [MOD d])
    (he : d.gcd (x-a) = d.gcd (y-a)) (hxy : x ≤ y) :
    2*x ≡ 2*y [MOD d] := by
  let e := d.gcd (x-a)
  have hd₁ : d ∣ (x+a)*e := root_gcd_mul hax hx
  have hd₂ : d ∣ (y+a)*e := by change d ∣ (y+a)*d.gcd (x-a); rw [he]; exact root_gcd_mul hay hy
  have hex : e ∣ x-a := Nat.gcd_dvd_right _ _
  have hey : e ∣ y-a := by change d.gcd (x-a) ∣ y-a; rw [he]; exact Nat.gcd_dvd_right d (y-a)
  have hd₃ : d ∣ (y-x)*e := by
    have h := Nat.dvd_sub hd₂ hd₁
    rw [← Nat.sub_mul, Nat.add_sub_add_right] at h
    exact h
  have hde : e ∣ y-x := by
    rw [show y-x = (y-a)-(x-a) by omega]
    exact Nat.dvd_sub hey hex
  have hd₄ : d ∣ (x+a)*(y-x) := hd₁.trans (mul_dvd_mul_left _ hde)
  have hd₅ : d ∣ (x-a)*(y-x) := by
    rw [mul_comm]
    exact hd₃.trans (mul_dvd_mul_left _ hex)
  have h := Nat.dvd_sub hd₄ hd₅
  rw [← Nat.sub_mul, show x+a-(x-a) = a*2 by omega, mul_assoc] at h
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left _ hxy), ← Nat.mul_sub]
  exact ha.dvd_of_dvd_mul_left h

private theorem square_root_card {d : ℕ} (hd : 0 < d) (s : Finset ℕ)
    (hr : ∀ x ∈ s, x < d) (hc : ∀ x ∈ s, d.Coprime x)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x^2 ≡ y^2 [MOD d]) :
    #s ≤ 2 * #d.divisors := by
  rcases s.eq_empty_or_nonempty with h|hne
  · simp [h]
  let a := s.min' hne
  have ha : a ∈ s := s.min'_mem hne
  have hm : ∀ x ∈ s, a ≤ x := fun x hx => s.min'_le x hx
  let f (x : ℕ) := (2*x/d, d.gcd (x-a))
  have hle : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x ≤ y → x = y := by
    intro x hx y hy hf hxy
    have hq : 2*x/d = 2*y/d := congrArg Prod.fst hf
    have hg : d.gcd (x-a) = d.gcd (y-a) := congrArg Prod.snd hf
    have hrem : 2*x%d = 2*y%d := root_doubled (hc a ha) (hm x hx) (hm y hy)
      (hs a ha x hx) (hs a ha y hy) hg hxy
    have hh := Nat.mod_add_div (2*x) d
    rw [hq, hrem, Nat.mod_add_div] at hh
    omega
  rw [show 2 * #d.divisors = #((range 2) ×ˢ d.divisors) by simp]
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    exact mem_product.mpr
      ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (Nat.mul_lt_mul_of_pos_left (hr x hx) (by decide))),
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd.ne'⟩⟩
  · intro x hx y hy hxy
    exact (le_total x y).elim (hle x hx y hy hxy) (fun h => (hle y hy x hx hxy.symm h).symm)

private theorem quartic_coprime {d x : ℕ} (h : d ∣ x^4+1) : d.Coprime x := by
  exact (Nat.coprime_pow_right_iff (show 0 < 4 by decide) d x).mp
    ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).of_dvd_left h)

/-- Root residues in the half-open interval from zero to the modulus. -/
theorem quartic_residues (d : ℕ) (hd : 0 < d) :
    #((range d).filter fun x => d ∣ x^4+1) ≤ 4 * #d.divisors ^ 2 := by
  let s := (range d).filter fun x => d ∣ x^4+1
  let f := fun x : ℕ => x^2%d
  have hr : ∀ x ∈ s, x < d := fun _ hx => mem_range.mp (mem_filter.mp hx).1
  have hc : ∀ x ∈ s, d.Coprime x := fun _ hx => quartic_coprime (mem_filter.mp hx).2
  have hv : ∀ x ∈ s.image f, d ∣ x^2+1 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have h : f z ≡ z^2 [MOD d] := Nat.mod_modEq _ _
    have hz' := (mem_filter.mp hz).2
    rw [show z^4 = (z^2)^2 by ring] at hz'
    exact Nat.modEq_zero_iff_dvd.mp (((h.pow 2).add_right 1).trans hz'.modEq_zero_nat)
  have he : #(s.image f) ≤ 2 * #d.divisors := by
    apply square_root_card hd
    · intro x hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hx
      exact Nat.mod_lt _ hd
    · intro x hx
      exact (Nat.coprime_pow_right_iff (show 0 < 2 by decide) d x).mp
        ((Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).of_dvd_left (hv x hx))
    · intro x hx y hy
      exact Nat.ModEq.add_right_cancel' 1
        ((hv x hx).modEq_zero_nat.trans (hv y hy).zero_modEq_nat)
  have hb : #s ≤ (2 * #d.divisors) * #(s.image f) := by
    apply card_le_mul_card_image_of_maps_to (f := f) (fun x hx => mem_image_of_mem f hx)
    intro b _
    apply square_root_card hd
    · exact fun x hx => hr x (mem_filter.mp hx).1
    · exact fun x hx => hc x (mem_filter.mp hx).1
    · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  exact hb.trans ((Nat.mul_le_mul_left _ he).trans (le_of_eq (by ring)))

/-- At most four times the square of the divisor count in each block of length d. -/
theorem quartic_roots (d N : ℕ) (hd : 0 < d) :
    #((Icc 1 N).filter fun x => d ∣ x^4+1) ≤ (N/d+1) * 4 * #d.divisors ^ 2 := by
  let s := (range d).filter fun x => d ∣ x^4+1
  let t := (Icc 1 N).filter fun x => d ∣ x^4+1
  have h : #t ≤ #((range (N/d+1)) ×ˢ s) := by
    refine card_le_card_of_injOn (fun x => (x/d,x%d)) ?_ ?_
    · intro x hx
      obtain ⟨hN, h⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hN).2)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), Nat.modEq_zero_iff_dvd.mp
          ((((Nat.mod_modEq x d).pow 4).add_right 1).trans h.modEq_zero_nat)⟩⟩
    · intro x _ y _ hxy
      have hh := Nat.mod_add_div x d
      rw [show x/d = y/d from congrArg Prod.fst hxy,
        show x%d = y%d from congrArg Prod.snd hxy, Nat.mod_add_div] at hh
      exact hh.symm
  rw [card_product, card_range] at h
  rw [mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (quartic_residues d hd))

end Sigma4
