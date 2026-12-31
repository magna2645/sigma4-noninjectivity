import S4Lean.Compute

/-!
# Executable integer price tests

The two small tables are defined as closed expressions. Compiled code
computes them once, independently of the number of columns. Their entries
are computed from exact integer operations, not supplied as input data.
-/

namespace Sigma4

private theorem groupPower_eq (d : ℕ) :
    groupPower d = (d.choose (d / 2)) ^ 256 := by
  have hc : centralPower d = (d.choose (d / 2)) ^ 256 := by
    rw [centralPower, chooseFast_eq _ _ (Nat.div_le_self _ _)]
  by_cases h : d < 13 <;> simp [groupPower, groupTable, h, hc]

theorem groupTest_iff (d c : ℕ) :
    groupTest d c = true ↔ 2 ^ (256 * d) ≤ 2 ^ c * (d.choose (d / 2)) ^ 256 := by
  rw [groupTest, decide_eq_true_iff, groupPower_eq]

theorem groupTest_sound {d c : ℕ} (h : groupTest d c = true) :
    2 ^ (256 * d) ≤ 2 ^ c * (d.choose (d / 2)) ^ 256 :=
  (groupTest_iff d c).mp h

theorem binTable_get {d : ℕ} (h : d ≤ 192) :
    binTable[d]? = some (∑ j : Fin (d+1),
      (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256)) := by
  have hd : d < 193 := Nat.lt_succ_of_le h
  rw [binTable, Array.getElem?_map, Array.getElem?_range, if_pos hd, Option.map_some,
    binEntry, total_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chooseFast_eq _ _ (Nat.le_of_lt_succ j.isLt)]

theorem binTest_iff (d c : ℕ) :
    binTest d c = true ↔ d ≤ 192 ∧
      256 * d * 2 ^ d ≤ c * 2 ^ d + ∑ j : Fin (d+1),
       (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256) := by
  rw [binTest, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  apply and_congr_right
  intro hd
  rw [binTable_get hd]
  rfl

theorem binTest_sound {d c : ℕ} (h : binTest d c = true) :
    256 * d * 2 ^ d ≤ c * 2 ^ d + ∑ j : Fin (d+1),
      (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256) :=
  ((binTest_iff d c).mp h).2

theorem rising_injective {d : ℕ} (f : Fin d → ℕ) (h : rising f = true) :
    Function.Injective f := by
  cases d with
  | zero => exact fun i => Fin.elim0 i
  | succ d =>
    rw [rising, every_iff] at h
    exact (Fin.strictMono_iff_lt_succ.mpr (fun i => of_decide_eq_true (h i))).injective

end Sigma4
