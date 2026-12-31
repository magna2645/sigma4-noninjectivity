import S4Lean.Progression

/-!
# Primitive pairs for the fourth-power sum

The common multiplier must be coprime to *both* reduced arguments.
The reduced arguments themselves need not be coprime.
-/

namespace Sigma4

structure Primitive (a b : ℕ) : Prop where
  left_pos : 0 < a
  right_pos : 0 < b
  ne : a ≠ b
  eq : sigma4 a = sigma4 b
  minimal : ∀ k u v : ℕ, a = u*k → b = v*k → k.Coprime (u*v) → k = 1

def endpoint (a : ℕ) := ∃ b, Primitive a b

theorem endpoint.pos {a : ℕ} (h : endpoint a) : 0 < a := by
  obtain ⟨_, hab⟩ := h
  exact hab.left_pos

end Sigma4
