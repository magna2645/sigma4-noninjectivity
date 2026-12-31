import S4Lean.Peel
import S4Lean.Mass

/-!
# Count small-complexity inputs over a fixed output

Each prime appearing once in n determines a distinct divisor of the output.
Products of at most J such primes can be padded with ones to length J.
The complementary factor has at most T^3 choices.
-/

namespace Sigma4
open Finset
open scoped Classical

private theorem short_products (A : Finset ℕ) (J : ℕ) :
    ∃ W : Finset ℕ, #W ≤ (#A+1)^J ∧
      ∀ s : Finset ℕ, s ⊆ A → #s ≤ J → (∏ p ∈ s, p) ∈ W := by
  induction J with
  | zero =>
    refine ⟨{1},by simp,fun s _ hs => ?_⟩
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [he]
  | succ J ih =>
    obtain ⟨W,hW,hw⟩ := ih
    refine ⟨((insert 1 A) ×ˢ W).image (fun x => x.1*x.2),?_,fun s hs hJ => ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product,pow_succ']
      exact Nat.mul_le_mul (card_insert_le _ _) hW
    · by_cases h : s.Nonempty
      · obtain ⟨p,hp⟩ := h
        have hJ' : #(s.erase p) ≤ J := by rw [card_erase_of_mem hp]; omega
        exact mem_image.mpr ⟨(p,∏ r ∈ s.erase p, r),mem_product.mpr
          ⟨mem_insert_of_mem (hs hp),hw _ ((erase_subset _ _).trans hs) hJ'⟩,
          mul_prod_erase s (fun x => x) hp⟩
      · rw [not_nonempty_iff_eq_empty.mp h,prod_empty]
        have h1 : 1 ∈ W := by simpa only [prod_empty] using hw ∅ (empty_subset _) (by simp)
        exact mem_image.mpr ⟨(1,1),mem_product.mpr ⟨mem_insert_self _ _,h1⟩,one_mul _⟩

private def limited (T J V m n : ℕ) : Prop :=
  corePart n ≤ T^3 ∧ (singles n).card ≤ J ∧ sigma4 n = sigma4 m ∧
    (sigma4 n).divisors.card ≤ V

private theorem limited_card (X T J V m : ℕ) (hm : 0 < m) :
    #((Icc 1 X).filter (limited T J V m)) ≤ T^3 * (V+1)^J := by
  let U := (Icc 1 X).filter (limited T J V m)
  by_cases hu : U.Nonempty
  case neg =>
    change #U ≤ _
    rw [not_nonempty_iff_eq_empty.mp hu,card_empty]
    exact Nat.zero_le _
  obtain ⟨x,hx⟩ := hu
  obtain ⟨_,_,he,hv⟩ := (mem_filter.mp hx).2
  rw [he] at hv
  let A := (Icc 1 X).filter (fun p => p^4+1 ∣ sigma4 m)
  have ha : #A ≤ V := by
    refine le_trans ?_ hv
    apply Finset.card_le_card_of_injOn (fun p : ℕ => p^4+1)
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hp).2,(sigma4_pos hm).ne'⟩
    · intro p _ q _ heq
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) (Nat.add_right_cancel heq)
  obtain ⟨W,hW,hw⟩ := short_products A J
  have sub : U ⊆ (Icc 1 (T^3) ×ˢ W).image (fun x => x.1*x.2) := by
    intro n hn
    obtain ⟨hn,ht,hj,heq,_⟩ := mem_filter.mp hn
    obtain ⟨hn₀,hnX⟩ := mem_Icc.mp hn
    have hs : singles n ⊆ A := by
      intro p hp
      have hpX := (Nat.le_of_dvd hn₀ (single_dvd hp)).trans hnX
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(single_prime hp).pos,hpX⟩,
        heq ▸ sigma4_sub hn₀ hp⟩
    exact mem_image.mpr ⟨(corePart n,∏ p ∈ singles n,p),mem_product.mpr
      ⟨mem_Icc.mpr ⟨corePart_pos hn₀,ht⟩,hw _ hs hj⟩,(peel n hn₀).symm⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact Nat.mul_le_mul_left _ (hW.trans (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) _))

private theorem limited_mass (X T J V m : ℕ) (hm : 0 < m) :
    mass X (limited T J V m) ≤ 2 * ((T:ℝ)^3 * ((V:ℝ)+1)^J) * (m:ℝ)⁻¹ := by
  let U := (Icc 1 X).filter (limited T J V m)
  have hc : (#U:ℝ) ≤ (T:ℝ)^3 * ((V:ℝ)+1)^J := by
    exact_mod_cast limited_card X T J V m hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  calc
    mass X (limited T J V m) ≤ ∑ _n ∈ U, 2/(m:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn,_,_,heq,_⟩ := mem_filter.mp hn
      have hn₀ : 0 < n := (mem_Icc.mp hn).1
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn₀
      have h : (m:ℝ) ≤ 2*(n:ℝ) := by
        exact_mod_cast (lt_two_mul_of_sigma4_eq hn₀ heq).le
      rw [← one_div, div_le_div_iff₀ hn' hm',one_mul]
      exact h
    _ ≤ ((T:ℝ)^3 * ((V:ℝ)+1)^J) * (2/(m:ℝ)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Transfer a reciprocal-mass bound on possible partners m to the original
inputs n. Restrictions on the common output are imposed before the transfer. -/
theorem mass_transfer (X T J V : ℕ) (P : ℕ → Prop) :
    mass X (fun n => corePart n ≤ T^3 ∧ (singles n).card ≤ J ∧
      ∃ m ∈ Icc 1 X, P m ∧ sigma4 n = sigma4 m ∧ (sigma4 n).divisors.card ≤ V) ≤
      2 * ((T:ℝ)^3 * ((V:ℝ)+1)^J) * mass X P := by
  let s := (Icc 1 X).filter P
  refine le_trans (b := mass X (fun n => ∃ m ∈ s, limited T J V m n)) ?_ ?_
  · apply mass_mono le_rfl
    rintro n _ _ ⟨ht,hj,m,hm,hp,he,hv⟩
    exact ⟨m,mem_filter.mpr ⟨hm,hp⟩,ht,hj,he,hv⟩
  refine (mass_ex X s (limited T J V)).trans ?_
  rw [mass,mul_sum]
  exact sum_le_sum fun m hm => limited_mass X T J V m (mem_Icc.mp (mem_filter.mp hm).1).1

end Sigma4
#print axioms Sigma4.mass_transfer
