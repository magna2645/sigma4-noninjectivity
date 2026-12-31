import S4Lean.Primitive

/-!
# Prime factors with multiplicity one

The complementary factor is a product of prime powers with exponent
at least two. Taking half of each of those exponents, rounded down,
gives a square divisor whose base cubed dominates the complement.
-/

namespace Sigma4
open Finset

def singles (n : ℕ) : Finset ℕ := n.primeFactors.filter fun p => ¬ p^2 ∣ n

def corePart (n : ℕ) := n / ∏ p ∈ singles n, p

def near (C p : ℕ) : Prop :=
  C^10 < p ∧ p.Prime ∧ ∃ q u v : ℕ, q.Prime ∧ p ≠ q ∧
    0 < u ∧ u ≤ C ∧ 0 < v ∧ v ≤ C ∧ (p^4+1)*v = (q^4+1)*u

theorem single_prime {p n : ℕ} (hp : p ∈ singles n) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem single_dvd {p n : ℕ} (hp : p ∈ singles n) : p ∣ n :=
  Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1

theorem singles_dvd (n : ℕ) : (∏ p ∈ singles n, p) ∣ n :=
  (prod_dvd_prod_of_subset _ _ (fun p => p)
    (show singles n ⊆ n.primeFactors from filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)

theorem peel (n : ℕ) (_hn : 0 < n) : n = corePart n * ∏ p ∈ singles n, p :=
  (Nat.div_mul_cancel (singles_dvd n)).symm

theorem corePart_pos {n : ℕ} (hn : 0 < n) : 0 < corePart n := by
  by_contra! h
  have := peel n hn
  rw [Nat.eq_zero_of_le_zero h, zero_mul] at this
  omega

theorem singles_coprime {p n t : ℕ} (hp : p ∈ singles n) (ht : n = t*p) :
    p.Coprime t := by
  rw [(single_prime hp).coprime_iff_not_dvd]
  intro h
  apply (mem_filter.mp hp).2
  rw [ht, sq]
  exact Nat.mul_dvd_mul h dvd_rfl

theorem Primitive.disjoint {a b : ℕ} (h : Primitive a b) :
    Disjoint (singles a) (singles b) := by
  rw [Finset.disjoint_left]
  intro p ha hb
  have h1 := (Nat.div_mul_cancel (single_dvd ha)).symm
  have h2 := (Nat.div_mul_cancel (single_dvd hb)).symm
  exact (single_prime ha).ne_one (h.minimal p _ _ h1 h2
    ((singles_coprime ha h1).mul_right (singles_coprime hb h2)))

theorem sigma4_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    sigma4 (∏ p ∈ s, p) = ∏ p ∈ s, (p^4 + 1) := by
  change ArithmeticFunction.sigma 4 (∏ p ∈ s, p) = _
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod]
  · refine Finset.prod_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.sigma_apply, (hs p hp).divisors]
    simp [Ne.symm (hs p hp).ne_one, Nat.add_comm]
  · exact fun i hi j hj hij => (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hij

theorem sigma_peel (n : ℕ) (hn : 0 < n) :
    sigma4 n = sigma4 (corePart n) * ∏ p ∈ singles n, (p^4 + 1) := by
  have hcp : (corePart n).Coprime (∏ p ∈ singles n, p) := by
    refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.symm ?_
    rw [(single_prime hp).coprime_iff_not_dvd]
    intro hd
    apply (mem_filter.mp hp).2
    rw [sq]
    exact (Nat.mul_dvd_mul hd (dvd_prod_of_mem (fun p => p) hp)).trans (peel n hn).symm.dvd
  exact (congrArg sigma4 (peel n hn)).trans <| (sigma4_mul hcp).trans <|
    congrArg (sigma4 (corePart n) * ·) (sigma4_prod_primes fun _ hp => single_prime hp)

theorem sigma4_sub {n : ℕ} (hn : 0 < n) {p : ℕ} (hp : p ∈ singles n) :
    p^4+1 ∣ sigma4 n := by
  rw [sigma_peel n hn]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun i => i^4 + 1) hp) _

theorem singles_card (n : ℕ) (hn : 0 < n) :
    2^(singles n).card ≤ n.divisors.card := by
  calc
    _ ≤ 2^n.primeFactors.card :=
      Nat.pow_le_pow_right (by decide) (card_le_card (filter_subset _ _))
    _ = ∏ _ ∈ n.primeFactors, (2 : ℕ) := (prod_const _).symm
    _ ≤ n.divisors.card := by
      rw [Nat.card_divisors hn.ne']
      refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have h : 1 ≤ n.factorization p :=
        ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.ne').mp
          (by rw [pow_one]; exact Nat.dvd_of_mem_primeFactors hp)
      omega

theorem corePart_eq (n : ℕ) (hn : 0 < n) :
    corePart n = ∏ p ∈ n.primeFactors with p^2 ∣ n, p^(n.factorization p) := by
  have hs : (∏ p ∈ singles n, p^(n.factorization p)) = ∏ p ∈ singles n, p := by
    refine prod_congr rfl fun p hp => ?_
    have he := (single_prime hp).pow_dvd_iff_le_factorization (k := 2) hn.ne'
    have he' : 1 ≤ n.factorization p :=
      ((single_prime hp).pow_dvd_iff_le_factorization hn.ne').mp
        (by rw [pow_one]; exact single_dvd hp)
    have h2 := (mem_filter.mp hp).2
    rw [show n.factorization p = 1 by omega, pow_one]
  refine Nat.mul_right_cancel (show 0 < ∏ p ∈ singles n, p from
    prod_pos fun _ hp => (single_prime hp).pos) ?_
  rw [← peel n hn, ← hs]
  unfold singles
  rw [prod_filter_mul_prod_filter_not, ← Nat.prod_factorization_eq_prod_primeFactors
    (fun p e => p^e), Nat.factorization_prod_pow_eq_self hn.ne']

theorem square_core (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, d^2 ∣ n ∧ corePart n ≤ d^3 := by
  let s := n.primeFactors.filter fun p => p^2 ∣ n
  refine ⟨∏ p ∈ s, p^(n.factorization p / 2), ?_, ?_⟩
  · have hcore : corePart n ∣ n :=
      (dvd_mul_right _ _).trans (peel n hn).symm.dvd
    refine dvd_trans ?_ hcore
    rw [← prod_pow, corePart_eq n hn]
    refine prod_dvd_prod_of_dvd _ _ fun p _ => ?_
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · rw [← prod_pow, corePart_eq n hn]
    refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors h1
    have hexp := (hp'.pow_dvd_iff_le_factorization hn.ne').mp h2
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hp'.pos (by omega)

end Sigma4
