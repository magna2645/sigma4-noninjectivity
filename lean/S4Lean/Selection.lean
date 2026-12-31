import S4Lean.Forest
import S4Lean.Mask
import S4Lean.Binomial
import S4Lean.Budget

namespace Sigma4
open Finset
noncomputable section

theorem ones_le {d : ℕ} (x : Fin d → Bool) : ones x ≤ d := by
  calc
    _ ≤ ∑ _i : Fin d, 1 := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

abbrev Good {A : Type} [Fintype A] {d : ℕ} (f : A → Fin d) (l : ℝ) :=
  ∃ w : Fin d → ℝ, (∀ b, 0 ≤ w b) ∧ (∑ b, w b ≤ 1) ∧
    (∀ a, 0 < w (f a)) ∧ ∑ a, -Real.log (w (f a)) ≤ (Fintype.card A : ℝ) * l

theorem uniform {A : Type} [Fintype A] {d : ℕ} (hd : 0 < d)
    (f : A → Fin d) {l : ℝ} (hl : Real.log (d : ℝ) ≤ l) : Good f l := by
  have h : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨fun _ => (d : ℝ)⁻¹, fun _ => (inv_pos.mpr h).le, ?_, fun _ => inv_pos.mpr h, ?_⟩
  · simp [nsmul_eq_mul, h.ne']
  · simp only [Real.log_inv, neg_neg, sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

namespace Forest
variable {I R J U : Type} [Fintype I] [Fintype R] [Fintype J] (T : Forest I R J)

abbrev Input := (R → Bool) × (∀ j, Mask (T.t j))

def bits (a : T.Input) : I → Bool :=
  T.codeEquiv.symm (a.1, fun j => (a.2 j).val)

theorem bits_inj : Function.Injective T.bits := by
  intro a b h
  have h' : (a.1, fun j => (a.2 j).val) = (b.1, fun j => (b.2 j).val) :=
    T.codeEquiv.symm.injective h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h'
  apply Prod.ext
  · exact h1
  · exact funext fun j => Subtype.ext (congrFun h2 j)

def flip (c : ℕ) : T.Input ≃ T.Input :=
  let f := fun a : T.Input => ((fun r => decide (T.color (T.root r) = c) ^^ a.1 r), a.2)
  have ff : Function.Involutive f := by
    intro a
    apply Prod.ext
    swap
    · rfl
    funext r
    simp [f]
  ⟨f, f, ff, ff⟩

theorem bits_flip (c : ℕ) (a : T.Input) (i : I) :
    T.bits (T.flip c a) i = (decide (T.color i = c) ^^ T.bits a i) :=
  T.flip_raw (a.1, fun j => (a.2 j).val) c i

def groupRows (j : J) : Fin (T.t j + 1) → I := Fin.cons (T.parent j) (T.child j)

theorem central (a : T.Input) (j : J) :
    (T.t j + 1) / 2 ≤ ones (fun k => T.bits a (T.groupRows j k)) ∧
    ones (fun k => T.bits a (T.groupRows j k)) ≤ (T.t j + 2) / 2 := by
  have he : ones (fun k => T.bits a (T.groupRows j k)) =
      (if T.bits a (T.parent j) then 1 else 0 : ℕ) +
      ones (fun i => T.bits a (T.parent j) ^^ (a.2 j).val i) := by
    unfold ones
    rw [Fin.sum_univ_succ]
    simp only [groupRows, Fin.cons_zero, Fin.cons_succ, bits, T.decode_child]
  rw [he]
  exact mask_bound _ _ _

def spread (t : ℕ) : ℕ := 1 + (t+1)%2

def centralCount (a : T.Input) (j : J) : Fin (spread (T.t j)) :=
  ⟨ones (fun k => T.bits a (T.groupRows j k)) - (T.t j + 1) / 2, by
    have h := T.central a j
    unfold spread
    omega⟩

theorem centralCount_eq {a b : T.Input} (j : J)
    (h : T.centralCount a j = T.centralCount b j) :
    ones (fun k => T.bits a (T.groupRows j k)) =
    ones (fun k => T.bits b (T.groupRows j k)) := by
  have ha := T.central a j
  have hb := T.central b j
  have he := congrArg Fin.val h
  simp only [centralCount] at he
  omega

variable [DecidableEq R] [DecidableEq J]

def regular {d : ℕ} (row : Fin d → I) (a : T.Input) : Fin (d+1) :=
  ⟨ones (fun k => T.bits a (row k)), Nat.lt_succ_of_le (ones_le _)⟩

def BinBound (d c : ℕ) : Prop :=
  256 * d * 2 ^ d ≤ c * 2 ^ d +
    ∑ j : Fin (d+1), (d.choose j.val) * Nat.log2 ((d.choose j.val) ^ 256)

def Accept {d : ℕ} (row : Fin d → I) (c : ℕ) : Prop :=
  (d+1)^256 ≤ 2^c ∨ (Function.Injective (T.color ∘ row) ∧ BinBound d c)

theorem accept_good {d : ℕ} (row : Fin d → I) (c : ℕ) (h : T.Accept row c) :
    Good (T.regular row) ((c : ℝ) * Real.log 2 / 256) := by
  rcases h with h | ⟨hinj,hb⟩
  · exact uniform (Nat.succ_pos d) _ (log_uniform_le (Nat.succ_pos d) h)
  · refine binom_weight_bound d (fun a k => T.bits a (row k))
      (fun k => T.flip (T.color (row k))) ?_ ?_ _ (fun _ => rfl) (Fintype.card_fin _) c hb
    · intro i a
      simp only [T.bits_flip, decide_true, Bool.true_xor]
    · intro i j a h
      have ne : T.color (row j) ≠ T.color (row i) := hinj.ne h.symm
      simp [T.bits_flip, ne]

variable [Fintype U]
def degree (d : U → ℕ) : J ⊕ U → ℕ
  | .inl j => T.t j + 1
  | .inr u => d u

def rowMap {d : U → ℕ} (row : ∀ u, Fin (d u) → I) :
    ∀ q, Fin (T.degree d q) → I
  | .inl j => T.groupRows j
  | .inr u => row u

def outSize (d : U → ℕ) : J ⊕ U → ℕ
  | .inl j => spread (T.t j)
  | .inr u => d u + 1

def out {d : U → ℕ} (row : ∀ u, Fin (d u) → I) (a : T.Input) :
    ∀ q, Fin (T.outSize d q)
  | .inl j => T.centralCount a j
  | .inr u => T.regular (row u) a

def loss (price : U → ℕ) : J ⊕ U → ℝ
  | .inl j => Real.log (spread (T.t j) : ℝ)
  | .inr u => (price u : ℝ) * Real.log 2 / 256

def GroupBound (d c : ℕ) : Prop := 2 ^ (256 * d) ≤ 2 ^ c * d.choose (d/2) ^ 256

theorem forest_collision {d : U → ℕ} (row : ∀ u, Fin (d u) → I)
    (c : J → ℕ) (price : U → ℕ)
    (hc : ∀ j, GroupBound (T.t j+1) (c j))
    (hu : ∀ u, T.Accept (row u) (price u))
    (h : (∑ j, c j) + (∑ u, price u) < 256 * Fintype.card I) :
    ∃ x y : I → Bool, x ≠ y ∧ ∀ q, ones (fun k => x (T.rowMap row q k)) =
        ones (fun k => y (T.rowMap row q k)) := by
  classical
  have hg (q : J ⊕ U) : Good (fun a => T.out row a q) (T.loss price q) := by
    cases q with
    | inl j =>
      exact uniform (show 0 < spread (T.t j) by unfold spread; omega)
        (fun a => T.centralCount a j) le_rfl
    | inr u => exact T.accept_good (row u) (price u) (hu u)
  choose w hw ht hp hl using hg
  have htotal : ∑ q, T.loss price q < Real.log (Fintype.card T.Input) := by
    rw [Fintype.sum_sum_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_pi]
    rw [T.size] at h
    exact budget (R := R) T.t (fun j => (T.t j+1).choose ((T.t j+1)/2))
      (fun j => spread (T.t j)) (fun j => Fintype.card (Mask (T.t j))) c price
      (fun j => Nat.choose_pos (Nat.div_le_self _ _))
      (fun j => Nat.add_pos_left (by decide : 0 < 1) _) (fun j => card_mask (T.t j)) hc h
  obtain ⟨a,b,ne,eq⟩ := weighted_collision (T.out row) w (T.loss price)
      hw ht (fun a j => hp j a) hl htotal
  refine ⟨T.bits a, T.bits b, T.bits_inj.ne ne, ?_⟩
  rintro (j|u)
  · exact T.centralCount_eq j (congrFun eq (.inl j))
  · exact congrArg Fin.val (congrFun eq (.inr u))

end Forest
end
end Sigma4
