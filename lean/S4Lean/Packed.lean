import S4Lean.Checker

/-!
# Packed data reader

The entire reader is pure. Every operation is total. Malformed indices
are mapped to valid indices by reduction modulo the corresponding size.
What matters is that the resulting mathematical witness passes the test.
No property of the binary format, compressor or decoder is a hypothesis.
-/

namespace Sigma4.Packed

theorem sound (a p : Words) (h : verify a p = true) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n :=
  (data a p).sound h

theorem fromText (a p : Array String) (h : checkText a p = true) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m ≠ n ∧ sigma4 m = sigma4 n :=
  sound _ _ h

theorem noninj_of_check (matrix primes : Array String) (h : checkText matrix primes = true) :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) := by
  intro inj
  obtain ⟨m, n, hm, hn, ne, eq⟩ := fromText matrix primes h
  exact ne (congrArg Subtype.val (@inj ⟨m, hm⟩ ⟨n, hn⟩ eq))

end Sigma4.Packed
