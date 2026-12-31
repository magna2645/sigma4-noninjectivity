import S4Lean.Basic

/-!
# Controlling a divisor count by its small divisors
-/

namespace Sigma4
open Finset

theorem tau_mul_le (a b : ℕ) : (a*b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  let f := fun p : ℕ × ℕ => p.1 * p.2
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image f := by
    intro k hk
    obtain ⟨hd, hab⟩ := Nat.mem_divisors.mp hk
    obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hab
    exact mem_image.mpr ⟨(u,v), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hu,ha⟩, Nat.mem_divisors.mpr ⟨hv,hb⟩⟩, huv⟩
  exact (card_le_card h).trans (card_image_le.trans (le_of_eq (card_product _ _)))

/-- Extract a largest divisor d at most j, followed by one prime p of
the cofactor if it is nontrivial. Then d*p exceeds j. This costs at
most twice the small-divisor count per step. -/
theorem tau_small_bound {j y : ℕ} (hj : 0 < j) (hy : 0 < y) (k : ℕ)
    (h : y ≤ j^k) :
    y.divisors.card ≤ (2 * (y.divisors.filter (fun d => d ≤ j)).card)^k := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at *
    have : y = 1 := by omega
    simp [this]
  | succ k ih =>
    let s := y.divisors.filter (fun d => d ≤ j)
    have hs : s.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hy.ne', hj⟩⟩
    have hs' : 0 < #s := card_pos.mpr hs
    let d := s.max' hs
    have hdm : d ∈ s := s.max'_mem hs
    obtain ⟨hdiv, hdj⟩ := mem_filter.mp hdm
    obtain ⟨a, ha⟩ := (Nat.mem_divisors.mp hdiv).1
    have ht : #d.divisors ≤ #s := by
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨Nat.divisors_subset_of_dvd hy.ne' ((Nat.mem_divisors.mp hdiv).1) hi,
        (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos ((Nat.mem_divisors.mp hdiv).1) hy)
          ((Nat.mem_divisors.mp hi).1)).trans hdj⟩
    change #y.divisors ≤ (2 * #s)^(k+1)
    by_cases ha' : a = 1
    · rw [ha', mul_one] at ha
      exact (ha.symm ▸ ht : #y.divisors ≤ #s).trans
        ((show #s ≤ (2 * #s)^1 by simp; omega).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
    let p := a.minFac
    have hp : p.Prime := Nat.minFac_prime ha'
    obtain ⟨z,hz⟩ := Nat.minFac_dvd a
    have he : y = (d*p)*z := by rw [ha, hz, mul_assoc]
    have hdp : d*p ∣ y := ⟨z,he⟩
    have hbig : j < d*p := by
      by_contra! hle
      have he' : d*p ∈ s := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdp,hy.ne'⟩,hle⟩
      have hle' : d*p ≤ d := s.le_max' _ he'
      have hd : 0 < d := Nat.pos_of_dvd_of_pos ((Nat.mem_divisors.mp hdiv).1) hy
      have := Nat.le_of_mul_le_mul_left (show d*p ≤ d*1 by simpa) hd
      exact (not_le.mpr hp.one_lt) this
    have hzy : z ∣ y := he.symm ▸ dvd_mul_left z (d*p)
    have hzp := Nat.pos_of_dvd_of_pos hzy hy
    have hzz : z ≤ j^k := by
      apply Nat.le_of_mul_le_mul_left _ hj
      rw [pow_succ',he] at h
      exact (Nat.mul_le_mul_right _ hbig.le).trans h
    have hzs : z.divisors.filter (fun i => i ≤ j) ⊆ s :=
      filter_subset_filter _ (Nat.divisors_subset_of_dvd hy.ne' hzy)
    have hp' : #p.divisors = 2 := by simp [hp.divisors, Ne.symm hp.ne_one]
    calc
      #y.divisors = #(d*p*z).divisors := by rw [he]
      _ ≤ #(d*p).divisors * #z.divisors := tau_mul_le _ _
      _ ≤ (2 * #s) * (2 * #s)^k := by
        apply Nat.mul_le_mul
        · exact (tau_mul_le _ _).trans (by rw [hp',mul_comm]; exact Nat.mul_le_mul_left _ ht)
        · exact (ih hzp hzz).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_le_card hzs)) _)
      _ = _ := by rw [pow_succ']

theorem many_small_five (j : ℕ) (hj : 0 < j) :
    (j^4+1).divisors.card ≤ 32 * ((j^4+1).divisors.filter (fun d => d ≤ j)).card ^ 5 := by
  by_cases h : j = 1
  · subst j
    decide
  have ht : j^4+1 ≤ j^5 := by
    rw [show j^5 = j^4*j by ring]
    have hp := Nat.pow_pos (n:=4) hj
    have := Nat.mul_le_mul_left (j^4) (show 2 ≤ j by omega)
    omega
  have h' := tau_small_bound hj (Nat.succ_pos _) 5 ht
  rw [mul_pow] at h'
  exact h'

theorem many_small (j : ℕ) (hj : 0 < j) :
    (j^4+1).divisors.card ≤ 32 * ((j^4+1).divisors.filter (fun d => d ≤ j)).card ^ 12 := by
  apply (many_small_five j hj).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_right
    (card_pos.mpr ⟨1,mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (Nat.succ_ne_zero _),hj⟩⟩)
    (by decide)

end Sigma4
