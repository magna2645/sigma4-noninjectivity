import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# A rooted certificate for the forest

Give the roots, a parent for each group, and an ordering of its children.
The rank strictly increases along a parent-child arc. The colour is any
label constant along arcs. It is allowed to merge connected components.
The transformation from row bits to root bits and edge differences is a
bijection. This proves the count independently of any union-find code.
-/
namespace Sigma4
open Finset

structure Forest (I R J : Type) [Fintype I] [Fintype R] [Fintype J] where
  t : J → ℕ
  root : R → I
  parent : J → I
  child : ∀ j, Fin (t j) → I
  rank : I → ℕ
  color : I → ℕ
  size : Fintype.card I = Fintype.card R + ∑ j, t j
  cover : ∀ i, (∃ r, i = root r) ∨ (∃ j k, i = child j k)
  lower : ∀ j k, rank (parent j) < rank (child j k)
  same : ∀ j k, color (parent j) = color (child j k)

namespace Forest
variable {I R J : Type} [Fintype I] [Fintype R] [Fintype J] (T : Forest I R J)

abbrev Raw := (R → Bool) × (∀ j, Fin (T.t j) → Bool)

def encode (x : I → Bool) : T.Raw :=
  (fun r => x (T.root r), fun j k => x (T.parent j) ^^ x (T.child j k))

theorem encode_inj : Function.Injective T.encode := by
  intro x y h
  have key (n : ℕ) : ∀ i, T.rank i = n → x i = y i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      rcases T.cover i with ⟨r,rfl⟩ | ⟨j,k,rfl⟩
      · exact congrArg (fun z : T.Raw => z.1 r) h
      · have hp := ih _ ((T.lower j k).trans_eq hi) (T.parent j) rfl
        have hh : (x (T.parent j) ^^ x (T.child j k)) =
            (y (T.parent j) ^^ y (T.child j k)) :=
          congrArg (fun z : T.Raw => z.2 j k) h
        rw [hp] at hh
        cases hpy : y (T.parent j) <;> simpa [hpy] using hh
  exact funext fun i => key _ i rfl

noncomputable def codeEquiv : (I → Bool) ≃ T.Raw := by
  classical
  refine Equiv.ofBijective T.encode
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨T.encode_inj, ?_⟩)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_fin]
  rw [T.size, pow_add, prod_pow_eq_pow_sum]

@[simp] theorem decode_root (z : T.Raw) (r : R) :
    T.codeEquiv.symm z (T.root r) = z.1 r :=
  congrArg (fun w : T.Raw => w.1 r) (T.codeEquiv.apply_symm_apply z)

theorem decode_child (z : T.Raw) (j : J) (k : Fin (T.t j)) :
    T.codeEquiv.symm z (T.child j k) =
    (T.codeEquiv.symm z (T.parent j) ^^ z.2 j k) := by
  have hh : (T.codeEquiv.symm z (T.parent j) ^^ T.codeEquiv.symm z (T.child j k)) =
      z.2 j k := congrArg (fun w : T.Raw => w.2 j k) (T.codeEquiv.apply_symm_apply z)
  rw [← hh, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem flip_raw (z : T.Raw) (a : ℕ) (i : I) :
    T.codeEquiv.symm (fun r => decide (T.color (T.root r) = a) ^^ z.1 r, z.2) i =
      (decide (T.color i = a) ^^ T.codeEquiv.symm z i) := by
  have eq : T.codeEquiv (fun i => decide (T.color i = a) ^^ T.codeEquiv.symm z i) =
      (fun r => decide (T.color (T.root r) = a) ^^ z.1 r, z.2) := by
    change T.encode (fun i => decide (T.color i = a) ^^ T.codeEquiv.symm z i) = _
    apply Prod.ext
    · funext r
      simp [encode]
    · funext j k
      simp only [encode, T.same j k, T.decode_child z j k]
      generalize decide (T.color (T.child j k) = a) = b
      generalize T.codeEquiv.symm z (T.parent j) = c
      cases b <;> cases c <;> simp
  exact congrFun (T.codeEquiv.symm_apply_eq.mpr eq.symm) i

end Forest
end Sigma4
