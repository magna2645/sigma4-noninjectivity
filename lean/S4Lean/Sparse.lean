import S4Lean.Arithmetic

/-!
# Sparse incidence certificates

One occurrence is one factor in a row product. The explicit equivalence
pairs the row-wise and column-wise enumerations of *all* occurrences,
including repetitions. Thus a column sum is an exponent even when two
occurrences of the same label belong to the same row.
-/

namespace Sigma4

/-- The products for a selected set of rows, regrouped by factor labels. -/
theorem sigma4_F_sparse {I Q : Type*} [Fintype I] [Fintype Q]
    (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (d : Q → ℕ) (row : ∀ j, Fin (d j) → I)
    (w : I → ℕ) (col : ∀ i, Fin (w i) → Q)
    (perm : (Σ i, Fin (w i)) ≃ (Σ j, Fin (d j)))
    (hrow : ∀ i, p i ^ 4 + 1 = ∏ k, q (col i k))
    (hmatch : ∀ i k, (perm ⟨i,k⟩).1 = col i k ∧ row (perm ⟨i,k⟩).1 (perm ⟨i,k⟩).2 = i)
    (x : I → Bool) :
    sigma4 (F p x) = ∏ j, q j ^ (∑ k, if x (row j k) then 1 else 0 : ℕ) := by
  rw [sigma4_F p hp hinj]
  calc
    _ = ∏ u : Σ i, Fin (w i), (if x u.1 then q (col u.1 u.2) else 1) := by
      rw [Fintype.prod_sigma]
      refine Fintype.prod_congr _ _ fun i => ?_
      cases h : x i <;> simp [h, hrow i]
    _ = ∏ v : Σ j, Fin (d j), q v.1 ^ (if x (row v.1 v.2) then 1 else 0 : ℕ) := by
      apply Fintype.prod_equiv perm
      rintro ⟨i, k⟩
      obtain ⟨hc, hr⟩ := hmatch i k
      dsimp only
      rw [hr, hc]
      split <;> simp
    _ = _ := by
      rw [Fintype.prod_sigma]
      exact Fintype.prod_congr _ _ fun j =>
        Finset.prod_pow_eq_pow_sum Finset.univ (fun k => if x (row j k) then 1 else 0) (q j)

/-- Equal counts in all columns give the required collision. -/
theorem sparse_collision {I Q : Type*} [Fintype I] [Fintype Q]
    (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (d : Q → ℕ) (row : ∀ j, Fin (d j) → I)
    (w : I → ℕ) (col : ∀ i, Fin (w i) → Q)
    (perm : (Σ i, Fin (w i)) ≃ (Σ j, Fin (d j)))
    (hrow : ∀ i, p i ^ 4 + 1 = ∏ k, q (col i k))
    (hmatch : ∀ i k, (perm ⟨i,k⟩).1 = col i k ∧ row (perm ⟨i,k⟩).1 (perm ⟨i,k⟩).2 = i)
    (x y : I → Bool) (hne : x ≠ y)
    (heq : ∀ j, (∑ k, if x (row j k) then 1 else 0 : ℕ) =
       ∑ k, if y (row j k) then 1 else 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n := by
  refine ⟨F p x, F p y, F_pos p hp x, F_pos p hp y, (F_injective p hp hinj).ne hne, ?_⟩
  have hr := sigma4_F_sparse p hp hinj q d row w col perm hrow hmatch
  rw [hr, hr]
  simp_rw [heq]

/-- A forward index with a checked left inverse covers every occurrence as
soon as the two incidence lists have equal lengths. The backward position
may be provided as a natural number, without a separate bound check. -/
theorem sparse_of_leftInverse {I Q : Type*} [Fintype I] [Fintype Q]
    (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (hinj : Function.Injective p)
    (q : Q → ℕ) (d : Q → ℕ) (row : ∀ j, Fin (d j) → I)
    (w : I → ℕ) (fw : (Σ i, Fin (w i)) → (Σ j, Fin (d j)))
    (back : ∀ j, Fin (d j) → ℕ) (hs : (∑ i, w i) = ∑ j, d j)
    (hrow : ∀ i, p i ^ 4 + 1 = ∏ k, q (fw ⟨i,k⟩).1)
    (hmatch : ∀ i k, row (fw ⟨i,k⟩).1 (fw ⟨i,k⟩).2 = i ∧
        back (fw ⟨i,k⟩).1 (fw ⟨i,k⟩).2 = k.val)
    (x y : I → Bool) (hne : x ≠ y)
    (heq : ∀ j, (∑ k, if x (row j k) then 1 else 0 : ℕ) =
       ∑ k, if y (row j k) then 1 else 0) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n := by
  have bij : Function.Bijective fw := by
    apply (Fintype.bijective_iff_injective_and_card fw).mpr
    refine ⟨?_, by simpa only [Fintype.card_sigma, Fintype.card_fin] using hs⟩
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have hij : i = j := (hmatch i k).1.symm.trans
      ((congrArg (fun u => row u.1 u.2) h).trans (hmatch j l).1)
    subst j
    have hkl : k.val = l.val := (hmatch i k).2.symm.trans
      ((congrArg (fun u => back u.1 u.2) h).trans (hmatch i l).2)
    exact congrArg (Sigma.mk i) (Fin.ext hkl)
  exact sparse_collision p hp hinj q d row w (fun i k => (fw ⟨i,k⟩).1)
    (Equiv.ofBijective fw bij) hrow (fun i k => ⟨rfl, (hmatch i k).1⟩) x y hne heq

end Sigma4
