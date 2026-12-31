import S4Lean.Density

open Filter Topology

example : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≠ b ∧
    (∑ d ∈ Nat.divisors a, d ^ 4) = ∑ d ∈ Nat.divisors b, d ^ 4 :=
  Sigma4.exists_collision

example : ¬Function.Injective
    (fun a : {n : ℕ // 0 < n} => ∑ d ∈ Nat.divisors a.val, d ^ 4) :=
  Sigma4.not_injective

example : ¬Tendsto (fun N : ℕ => (Sigma4.uniqueCount N : ℝ) / N) atTop (𝓝 1) :=
  Sigma4.global_uniqueness_not_density_one

#print axioms Sigma4.Packed.noninj_of_check
#print axioms Sigma4.not_injective
#print axioms Sigma4.global_uniqueness_not_density_one
