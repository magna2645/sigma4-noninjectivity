import S4Lean.Core
import Mathlib.NumberTheory.LucasPrimality

/-!
# Primality certificates for the row bases

Each entry contains a candidate prime p, a Lucas witness a, and a list of
indices of earlier entries whose values multiply to p-1. Repeated indices
encode multiplicity. The directed table allows different primes to reuse
the same subcertificates.
-/

namespace Sigma4.Pratt

private theorem powModAux_eq (a p k e : ℕ) (he : e < 2 ^ k) :
    powModAux a p k e = a ^ e % p := by
  induction k generalizing e with
  | zero =>
    rw [Nat.pow_zero] at he
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ he), powModAux, Nat.pow_zero]
  | succ k ih =>
    have hdiv : e / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← Nat.pow_succ]
      exact he
    have hd := Nat.div_add_mod e 2
    rw [Nat.two_mul] at hd
    simp only [powModAux, ih _ hdiv, Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.pow_add]
    rcases Nat.mod_two_eq_zero_or_one e with hr | hr
    · rw [hr, Nat.add_zero] at hd
      rw [if_pos hr, hd]
    · rw [hr] at hd
      rw [if_neg (by rw [hr]; decide), ← Nat.pow_succ, Nat.succ_eq_add_one, hd]

theorem powMod_eq (a e p : ℕ) : powMod a e p = a ^ e % p :=
  powModAux_eq a p (e.log2 + 1) e Nat.lt_log2_self

private theorem powMod_eq_one {a e p : ℕ} (hp : 1 < p) :
    powMod a e p = 1 ↔ (a : ZMod p) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
    ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hp]

private theorem mem_factors {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hfs : ∀ r ∈ fs, Nat.Prime r) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | cons r rs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq
        (hfs r List.mem_cons_self)).mp h))
    · exact List.mem_cons.mpr (Or.inr (ih (fun s hs => hfs s (List.mem_cons_of_mem _ hs)) h))

theorem checkStep_sound {p a : ℕ} {fs : List ℕ} (h : checkStep p a fs = true)
    (hfs : ∀ q ∈ fs, Nat.Prime q) : Nat.Prime p := by
  simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, bne_iff_ne] at h
  obtain ⟨hp, hprod, ha, hb⟩ := h
  change fs.prod = p - 1 at hprod
  apply lucas_primality p (a : ZMod p) ((powMod_eq_one hp).mp ha)
  intro q hq hd hpow
  rw [← hprod] at hd
  exact hb q (mem_factors hq fs hfs hd) ((powMod_eq_one hp).mpr hpow)

/-- The candidate, the Lucas witness, and indices of the factors of p-1. -/
structure Entry where
  p : ℕ
  a : ℕ
  deps : List ℕ

private def value (t : Array Entry) (i : ℕ) : ℕ :=
  if h : i < t.size then t[i].p else 0

private def checkRow (t : Array Entry) (i : ℕ) : Bool :=
  if h : i < t.size then
    let r := t[i]
    (r.deps.all fun j => decide (j < i)) && checkStep r.p r.a (r.deps.map (value t))
  else false

/-- Validate all rows, including the strict order of their dependencies. -/
def check (t : Array Entry) : Bool := (Array.range t.size).all (checkRow t)

/-- No assumption on the source of the proposed witnesses is needed. -/
theorem sound {t : Array Entry} (h : check t = true) (i : ℕ) (hi : i < t.size) :
    Nat.Prime t[i].p := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hrow := Array.all_eq_true.mp h i (by simpa only [Array.size_range] using hi)
    rw [Array.getElem_range] at hrow
    simp only [checkRow, dif_pos hi, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hrow
    apply checkStep_sound hrow.2
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hji := hrow.1 j hj
    have hjt := hji.trans hi
    rw [value, dif_pos hjt]
    exact ih j hji hjt

/-- A subcertificate for the smallest and largest bases of the forest sample.
    The other entries certify factors occurring in the Lucas tests. -/
def sample : Array Entry := #[
  ⟨2, 1, []⟩, ⟨3, 2, [0]⟩, ⟨13, 2, [0,0,1]⟩, ⟨5, 2, [0,0]⟩,
  ⟨11, 2, [0,3]⟩, ⟨23, 5, [0,4]⟩, ⟨139, 2, [0,1,5]⟩, ⟨2503, 3, [0,1,1,6]⟩,
  ⟨25031, 13, [0,3,7]⟩, ⟨577, 5, [0,0,0,0,0,0,1,1]⟩, ⟨2663, 5, [0,4,4,4]⟩,
  ⟨30731021, 2, [0,0,3,9,10]⟩, ⟨39999865705853, 2, [0,0,2,8,11]⟩]
set_option maxHeartbeats 2000000 in
theorem sample_checked : check sample = true := by decide +kernel
theorem smallest_base_prime : Nat.Prime 11 := sound sample_checked 4 (by decide)
theorem largest_base_prime : Nat.Prime 39999865705853 := sound sample_checked 12 (by decide)

-- Invalid witness, forward reference, composite candidate.
example : check #[⟨2, 1, []⟩, ⟨3, 1, [0]⟩] = false := by decide +kernel
example : check #[⟨3, 2, [1]⟩, ⟨2, 1, []⟩] = false := by decide +kernel
example : check #[⟨2, 1, []⟩, ⟨9, 2, [0,0,0]⟩] = false := by decide +kernel
end Sigma4.Pratt
