import S4Lean.Packed
import S4Lean.Accept

namespace Sigma4

theorem exists_collision :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n :=
  Packed.fromText Certificate.matrix Certificate.primes accepted

theorem not_injective :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Packed.noninj_of_check Certificate.matrix Certificate.primes accepted

#print axioms exists_collision
#print axioms not_injective
#check not_injective
end Sigma4
