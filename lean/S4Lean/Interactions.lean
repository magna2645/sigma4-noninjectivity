import S4Lean.Peel
namespace Sigma4
open Finset

def interaction (y n : ℕ) : ℕ :=
  ∏ p ∈ singles n, min p (Nat.gcd y (p^4+1))

end Sigma4
