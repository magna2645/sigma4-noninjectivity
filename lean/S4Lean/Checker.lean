import S4Lean.Selection
import S4Lean.Prices
import S4Lean.Sparse
import S4Lean.PrimeTable

/-!
# Executable certificate and end-to-end soundness theorem

All data fields below are untrusted. A successful Boolean check alone is
sufficient for a collision. No graph algorithm, factorization routine, or
external primality test is assumed correct.
-/

namespace Sigma4
open Finset

namespace Shape
variable {n r g : ℕ} (s : Shape n r g)

def tree (h : s.check = true) : Forest (Fin n) (Fin r) (Fin g) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, total_eq, every_iff, beq_iff_eq] at h
  refine ⟨s.t, s.root, s.parent, s.child, s.rank, s.color, ?_, ?_,
    fun j k => (h.2 j k).1, fun j k => (h.2 j k).2⟩
  · simpa only [Fintype.card_fin] using h.1.1
  · intro i
    have e := h.1.2 i
    cases hv : s.source i with
    | inl l => rw [hv] at e; exact Or.inl ⟨l,e.symm⟩
    | inr jk => rw [hv] at e; exact Or.inr ⟨jk.1,jk.2,e.symm⟩

end Shape

namespace Witness
variable {n r g u : ℕ} (w : Witness n r g u)


theorem select (hs : w.shape.check = true) (hp : w.checkPrice = true) :
    ∃ x y : Fin n → Bool, x ≠ y ∧ ∀ q,
      ones (fun k => x ((w.shape.tree hs).rowMap w.row q k)) =
      ones (fun k => y ((w.shape.tree hs).rowMap w.row q k)) := by
  simp only [checkPrice, Bool.and_eq_true, decide_eq_true_eq, total_eq, every_iff] at hp
  refine (w.shape.tree hs).forest_collision w.row w.cost w.price
    (fun j => groupTest_sound (hp.1.2 j)) ?_ ?_
  · intro v
    have hv := hp.2 v
    split at hv
    · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hv
      exact Or.inr ⟨rising_injective _ h1, binTest_sound h2⟩
    · exact Or.inl (of_decide_eq_true hv)
  · simpa only [Fintype.card_fin] using hp.1.1

/-- The only hypothesis is that the complete executable test accepts the data. -/
theorem sound (h : w.check = true) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n := by
  unfold check at h
  split at h
  case isFalse => contradiction
  case isTrue hs =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hc, hm⟩, hb⟩, ht⟩ := h
    obtain ⟨hp, hi⟩ := w.primes.bases n w.index ht hb
    obtain ⟨x, y, ne, he⟩ := w.select hs hc
    simp only [checkSlots, Bool.and_eq_true, decide_eq_true_eq, total_eq, every_iff,
      beq_iff_eq, productN_eq] at hm
    refine sparse_of_leftInverse w.base hp hi w.label (w.shape.degree w.d)
      (w.shape.rowMap w.row) w.width w.fw (fun j k => w.back j k.val)
      ?_ (fun i => (hm.2 i).1) (fun i => (hm.2 i).2) x y ne ?_
    · rw [Fintype.sum_sum_type]
      exact hm.1
    · rintro (j|v)
      · exact he (.inl j)
      · exact he (.inr v)

end Witness
end Sigma4
