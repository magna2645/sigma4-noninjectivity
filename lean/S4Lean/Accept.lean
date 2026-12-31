import S4Lean.Core
import Certificate.Data

/-! The exact input strings are part of the statement. No hash oracle. -/
namespace Sigma4
open Certificate

set_option maxHeartbeats 0 in
theorem accepted : Packed.checkText matrix primes = true := by
  native_decide

#print axioms accepted
end Sigma4
