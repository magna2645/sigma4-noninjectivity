import S4Lean.Pratt
import Mathlib.Order.Fin.Basic

/-!
# Indexed Lucas certificates

The columns can read a packed representation on demand. The test needs the
dependency list for just the current entry. There is no array of expanded
proof trees, and the table itself need not be sorted or duplicate-free.
The selected bases are separately checked in strictly increasing value order.
-/

namespace Sigma4

namespace PrimeTable

theorem sound (t : PrimeTable) (h : t.check = true) (i : ℕ) (hi : i < t.size) :
    Nat.Prime (t.p i) := by
  simp only [check, Array.all_eq_true', Array.mem_range, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨hrefs, hstep⟩ := h i hi
    apply Pratt.checkStep_sound hstep
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ih j (hrefs j hj) ((hrefs j hj).trans hi)

theorem bases (t : PrimeTable) (n : ℕ) (index : ℕ → ℕ)
    (h : t.check = true) (hb : t.checkBases n index = true) :
    (∀ i : Fin n, Nat.Prime (t.p (index i.val))) ∧
      Function.Injective (fun i : Fin n => t.p (index i.val)) := by
  simp only [checkBases, Array.all_eq_true', Array.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq] at hb
  refine ⟨fun i => t.sound h _ (hb i.val i.isLt).1, ?_⟩
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (hb (i.val + 1) (Nat.succ_lt_succ i.isLt)).2.resolve_left (Nat.succ_ne_zero _)

-- The table is not numerically ordered. Its last two rows have the same prime.
private def testTable : PrimeTable where
  size := 4
  p i := if i = 0 then 2 else if i = 1 then 5 else 3
  a i := if i = 0 then 1 else 2
  deps i := if i = 0 then [] else if i = 1 then [0, 0] else [0]

example : testTable.check = true := by decide +kernel
example : testTable.checkBases 3 (fun i => if i = 0 then 0 else 3 - i) = true := by decide +kernel
example : testTable.checkBases 2 (fun i => 2 + i) = false := by decide +kernel
example : testTable.checkBases 1 (fun _ => 4) = false := by decide +kernel
example : testTable.checkBases 3 id = false := by decide +kernel
example : ({testTable with deps := fun i => [i]} : PrimeTable).check = false := by decide +kernel

end PrimeTable
end Sigma4
