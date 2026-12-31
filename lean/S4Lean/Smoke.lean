import S4Lean.Core
import Certificate.Data

/-! This six-row control has correct data but insufficient savings. -/

namespace Sigma4
open Packed Certificate

private def test : Bool :=
  let a := word (matrix.map String.toUTF8)
  let p := word (primes.map String.toUTF8)
  let w := data a p
  let prime := w.primes
  let wrongLabel := { w with label := fun _ => 1 }
  let wrongBack := { w with back := fun _ _ => 0 }
  a 0 == 6 && w.shape.check && w.checkSlots &&
  prime.check && prime.checkBases (a 0) w.index &&
  !wrongLabel.checkSlots && !wrongBack.checkSlots &&
  !w.checkPrice && !checkText matrix primes

theorem fixture : test = true := by native_decide
#print axioms fixture

end Sigma4
