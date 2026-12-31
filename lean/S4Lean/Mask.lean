import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Central masks for an oriented group of rows

In a group of size `t + 1`, a parent bit and a mask of length `t` specify
all bits. Complementing the parent leaves the mask unchanged. For either
parent bit the number selected is central.
-/

open Finset

namespace Sigma4

def ones {I : Type} [Fintype I] (x : I → Bool) : ℕ :=
  ∑ i, if x i then 1 else 0

theorem ones_xor (I : Type) [Fintype I] (x : I → Bool) (p : Bool) :
    ones (fun i => p ^^ x i) = if p then Fintype.card I - ones x else ones x := by
  cases p with
  | false => simp
  | true =>
    have h : ones (fun i => true ^^ x i) + ones x = Fintype.card I := by
      unfold ones
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i : I, (1 : ℕ) := sum_congr rfl fun i _ => by cases hxi : x i <;> simp [hxi]
        _ = _ := by simp
    exact Nat.eq_sub_of_add_eq h

/-- For a fixed zero parent keep precisely those strings with central sum. -/
abbrev Mask (t : ℕ) :=
  {x : Fin t → Bool // (t + 1) / 2 ≤ ones x ∧ ones x ≤ (t + 2) / 2}

theorem mask_bound (t : ℕ) (p : Bool) (x : Mask t) :
    (t + 1) / 2 ≤ (if p then 1 else 0 : ℕ) + ones (fun i => p ^^ x.val i) ∧
    (if p then 1 else 0 : ℕ) + ones (fun i => p ^^ x.val i) ≤ (t + 2) / 2 := by
  have hx := x.property
  rw [ones_xor, Fintype.card_fin]
  cases p <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega

/-- A binary layer is in bijection with the subsets of the same cardinality. -/
theorem card_layer (t k : ℕ) :
    (univ.filter (fun x : Fin t → Bool => ones x = k)).card = t.choose k := by
  let support := fun x : Fin t → Bool => univ.filter (fun i => x i)
  have hs (x : Fin t → Bool) : (support x).card = ones x := by
    simp [support, ones, sum_boole]
  calc
    _ = ((univ : Finset (Fin t)).powersetCard k).card := by
      apply card_bij (fun x _ => support x)
      · intro x hx
        exact mem_powersetCard_univ.mpr ((hs x).trans (mem_filter.mp hx).2)
      · intro x _ y _ h
        funext i
        have hx : i ∈ support x ↔ i ∈ support y := by rw [h]
        simp only [support, mem_filter, mem_univ, true_and] at hx
        cases h1 : x i <;> cases h2 : y i <;> simp_all only [Bool.false_eq_true, iff_false,
          iff_true, not_true_eq_false]
      · intro s hs'
        let x := fun i => decide (i ∈ s)
        have he : support x = s := by ext; simp [support, x]
        exact ⟨x, mem_filter.mpr ⟨mem_univ _, by
          rw [← hs, he]; exact mem_powersetCard_univ.mp hs'⟩, he⟩
    _ = t.choose k := by rw [card_powersetCard, card_univ, Fintype.card_fin]

theorem card_mask (t : ℕ) :
    2 * Fintype.card (Mask t) =
      (1 + (t + 1) % 2) * Nat.choose (t + 1) ((t + 1) / 2) := by
  unfold Mask
  rw [Fintype.card_subtype]
  let k := (t + 1) / 2
  by_cases h : (t + 1) % 2 = 0
  · have e : (univ.filter fun x : Fin t → Bool =>
        (t + 1) / 2 ≤ ones x ∧ ones x ≤ (t + 2) / 2) =
        (univ.filter fun x : Fin t → Bool => ones x = k) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      omega
    have hsym := Nat.choose_symm (show k ≤ t by omega)
    rw [show t - k = k - 1 by omega] at hsym
    have hpascal : (t + 1).choose k = t.choose (k - 1) + t.choose k := by
      simpa only [show Nat.succ (k - 1) = k by omega] using Nat.choose_succ_succ t (k - 1)
    rw [e, card_layer, h, hpascal, hsym]
    omega
  · have e : (univ.filter fun x : Fin t → Bool =>
        (t + 1) / 2 ≤ ones x ∧ ones x ≤ (t + 2) / 2) =
        (univ.filter fun x : Fin t → Bool => ones x = k) ∪
        (univ.filter fun x : Fin t → Bool => ones x = k + 1) := by
      ext x
      simp only [mem_union, mem_filter, mem_univ, true_and]
      omega
    have hd : Disjoint (univ.filter fun x : Fin t → Bool => ones x = k)
        (univ.filter fun x : Fin t → Bool => ones x = k + 1) := by
      simp only [disjoint_left, mem_filter, mem_univ, true_and]
      intro x
      omega
    have hsym := Nat.choose_symm (show k ≤ t + 1 by omega)
    rw [show t + 1 - k = k + 1 by omega] at hsym
    rw [e, card_union_of_disjoint hd, card_layer, card_layer, ← Nat.choose_succ_succ,
      hsym, show (t + 1) % 2 = 1 by omega]

instance mask_nonempty (t : ℕ) : Nonempty (Mask t) := by
  apply Fintype.card_pos_iff.mp
  have hc := card_mask t
  have hp : 0 < (1 + (t + 1) % 2) * Nat.choose (t + 1) ((t + 1) / 2) :=
    Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  omega

end Sigma4
