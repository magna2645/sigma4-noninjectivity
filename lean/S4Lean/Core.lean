import Init

/-!
# The complete decidable test

No external routines. All executable definitions are in this module so
that Lean can compile the test independently of the analysis library.
The other modules prove soundness for these very same definitions.
-/
namespace Sigma4

/-- Check all entries. Once the accumulator is false no further call to
`f` is needed. -/
@[inline] def every (n : Nat) (f : Fin n → Bool) : Bool :=
  Fin.foldr n (fun i acc => acc && f i) true

@[inline] def total (n : Nat) (f : Fin n → Nat) : Nat :=
  Fin.foldr n (fun i acc => f i + acc) 0

@[inline] def productN (n : Nat) (f : Fin n → Nat) : Nat :=
  Fin.foldr n (fun i acc => f i * acc) 1

def fact (n : Nat) : Nat := productN n fun i => i.val + 1

/-- Linear number of multiplications. The branch for out-of-range
arguments agrees with the usual convention for binomial coefficients. -/
def chooseFast (n k : Nat) : Nat :=
  if k ≤ n then fact n / (fact k * fact (n-k)) else 0

def centralPower (d : Nat) : Nat := (chooseFast d (d / 2)) ^ 256

def groupTable : Array Nat := (Array.range 13).map centralPower

def groupPower (d : Nat) : Nat :=
  match groupTable[d]? with
  | some m => m
  | none => centralPower d

/-- All degrees are supported. Degrees up to twelve use the table. -/
def groupTest (d c : Nat) : Bool := decide (2 ^ (256 * d) ≤ 2 ^ c * groupPower d)

def binEntry (d : Nat) : Nat :=
  total (d + 1) fun j =>
    let m := chooseFast d j.val
    m * Nat.log2 (m ^ 256)

def binTable : Array Nat := (Array.range 193).map binEntry

/-- Unsupported degrees fail before the exponentiation. -/
def binTest (d c : Nat) : Bool :=
  decide (d ≤ 192) &&
    decide (256 * d * 2 ^ d ≤ c * 2 ^ d + binTable[d]?.getD 0)

/-- Adjacent comparisons suffice for distinct sorted labels. -/
def rising : {d : Nat} → (Fin d → Nat) → Bool
  | 0, _ => true
  | d + 1, f => every d fun i => decide (f i.castSucc < f i.succ)

namespace Pratt
def powModAux (a p : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % p
  | k + 1, e =>
    let r := powModAux a p k (e / 2)
    let s := r * r % p
    if e % 2 = 0 then s else s * a % p

/-- Square and multiply, reducing each intermediate product modulo p. -/
def powMod (a e p : Nat) : Nat := powModAux a p (e.log2 + 1) e

/-- The one-row test, given the prime values referenced by the row. -/
def checkStep (p a : Nat) (fs : List Nat) : Bool :=
  decide (1 < p) &&
    ((fs.foldr (· * ·) 1 == p - 1) &&
      ((powMod a (p - 1) p == 1) && fs.all fun q => powMod a ((p - 1) / q) p != 1))

end Pratt

structure PrimeTable where
  size : Nat
  p : Nat → Nat
  a : Nat → Nat
  deps : Nat → List Nat

namespace PrimeTable

/-- Every reference must be to a strictly earlier entry. -/
def check (t : PrimeTable) : Bool :=
  (Array.range t.size).all fun i =>
    let refs := t.deps i
    (refs.all fun j => decide (j < i)) &&
      Pratt.checkStep (t.p i) (t.a i) (refs.map t.p)

/-- Bounds and strict ordering of the first `n` bases.
Compare values, not row indices, since the table can contain duplicates. -/
def checkBases (t : PrimeTable) (n : Nat) (index : Nat → Nat) : Bool :=
  (Array.range n).all fun i =>
    decide (index i < t.size) &&
      (decide (i = 0) || decide (t.p (index (i - 1)) < t.p (index i)))

end PrimeTable

structure Shape (n r g : Nat) where
  t : Fin g → Nat
  root : Fin r → Fin n
  parent : Fin g → Fin n
  child : ∀ j, Fin (t j) → Fin n
  rank : Fin n → Nat
  color : Fin n → Nat
  source : Fin n → Fin r ⊕ (Sigma fun j => Fin (t j))

namespace Shape
variable {n r g : Nat} (s : Shape n r g)

def dest : Fin r ⊕ (Sigma fun j => Fin (s.t j)) → Fin n
  | .inl i => s.root i
  | .inr u => s.child u.1 u.2

def check : Bool :=
  decide (n = r + total g s.t) &&
  (every n fun i => s.dest (s.source i) == i) &&
  (every g fun j => every (s.t j) fun k =>
    decide (s.rank (s.parent j) < s.rank (s.child j k)) &&
    (s.color (s.parent j) == s.color (s.child j k)))


def degree {u : Nat} (d : Fin u → Nat) : Fin g ⊕ Fin u → Nat
  | .inl j => s.t j + 1
  | .inr v => d v

def rowMap {u : Nat} {d : Fin u → Nat} (row : ∀ v, Fin (d v) → Fin n) :
    ∀ q, Fin (s.degree d q) → Fin n
  | .inl j => fun k => Fin.cases (s.parent j) (s.child j) k
  | .inr v => row v

end Shape

/-- Shapes and non-selected columns, with both orientations of the slots. -/
structure Witness (n r g u : Nat) where
  shape : Shape n r g
  d : Fin u → Nat
  dpos : ∀ v, 0 < d v
  row : ∀ v, Fin (d v) → Fin n
  cost : Fin g → Nat
  price : Fin u → Nat
  mode : Fin u → Bool
  primes : PrimeTable
  index : Nat → Nat
  label : Fin g ⊕ Fin u → Nat
  width : Fin n → Nat
  forward : ∀ i, Fin (width i) → (Fin g ⊕ Fin u) × Nat
  back : Fin g ⊕ Fin u → Nat → Nat

namespace Witness
variable {n r g u : Nat} (w : Witness n r g u)

def checkPrice : Bool :=
  decide (total g w.cost + total u w.price < 256 * n) &&
  (every g fun j => groupTest (w.shape.t j+1) (w.cost j)) &&
  (every u fun v =>
    if w.mode v then rising (w.shape.color ∘ w.row v) && binTest (w.d v) (w.price v)
    else decide ((w.d v + 1)^256 ≤ 2 ^ w.price v))

abbrev base (i : Fin n) := w.primes.p (w.index i.val)

def fw (x : Sigma fun i => Fin (w.width i)) :
    Sigma fun j => Fin (w.shape.degree w.d j) :=
  let a := w.forward x.1 x.2
  ⟨a.1, ⟨a.2 % (w.shape.degree w.d a.1), Nat.mod_lt _ (by
    cases a.1 with
    | inl j => exact Nat.succ_pos _
    | inr v => exact w.dpos v)⟩⟩

def checkSlots : Bool :=
  let T := w.shape
  decide (total n w.width =
    total g (fun j => T.degree w.d (.inl j)) + total u (fun v => T.degree w.d (.inr v))) &&
  (every n fun i =>
    (w.base i ^ 4 + 1 == productN (w.width i) (fun k => w.label (w.fw ⟨i,k⟩).1)) &&
    (every (w.width i) fun k =>
      let a := w.fw ⟨i,k⟩
      (T.rowMap w.row a.1 a.2 == i) && (w.back a.1 a.2.val == k.val)))

def check : Bool :=
  if w.shape.check = true then
    w.checkPrice && w.checkSlots && w.primes.checkBases n w.index && w.primes.check
  else false


end Witness
end Sigma4

/-!
# Packed data reader

The entire reader is pure. Every operation is total. Malformed indices
are mapped to valid indices by reduction modulo the corresponding size.
What matters is that the resulting mathematical witness passes the test.
No property of the binary format, compressor or decoder is a hypothesis.
-/

namespace Sigma4.Packed

abbrev Words := Nat → Nat

def primeTable (p : Words) (n : Nat) : PrimeTable :=
  let off := fun i => 1 + n + 5*i
  { size := p 0
    p := fun i => p (off i) + 4294967296 * p (off i + 1)
    a := fun i => p (off i + 2)
    deps := fun i =>
      let start := p (off i + 3)
      (List.range (p (off i + 4))).map fun k => p (start + k) }

@[inline] def ix (n k : Nat) : Fin (n+1) := ⟨k % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def unpack (a p : Words) (N R G U : Nat) : Witness (N+1) (R+1) (G+1) (U+1) :=
  let roots := 4 + 6*(N+1)
  let columns := roots + (R+1)
  let line := fun (i : Fin (N+1)) => 4 + 6*i.val
  let col := fun j => columns + 5*j
  let index := fun (q : Fin (G+1) ⊕ Fin (U+1)) =>
    Sum.elim (fun j => j.val) (fun v => G + 1 + v.val) q
  let toQ := fun (j : Nat) => if j < G + 1 then Sum.inl (ix G j)
                             else Sum.inr (ix U (j-(G+1)))
  let rev := fun j k => a (col j + 4) + 2*k
  let row := fun j k => ix N (a (rev j k))
  let branch := fun (j : Fin (G+1)) => a (col j.val + 1) - 2
  let size := fun (v : Fin (U+1)) => a (col (G+1+v.val) + 1) - 1
  let s : Shape (N+1) (R+1) (G+1) := {
    t := fun j => branch j + 1
    root := fun l => ix N (a (roots + l.val))
    parent := fun j => row j.val 0
    child := fun j k => row j.val (k.val + 1)
    rank := fun i => a (line i)
    color := fun i => a (line i + 1)
    source := fun i =>
      let l := a (line i + 2)
      if l < R+1 then .inl (ix R l) else
        let j := ix G (l-(R+1))
        .inr ⟨j, ix (branch j) (a (line i + 3)-1)⟩ }
  { shape := s
    d := fun v => size v + 1
    dpos := fun _ => Nat.succ_pos _
    row := fun v k => row (G+1+v.val) k.val
    cost := fun j => a (col j.val + 2)
    price := fun v => a (col (G+1+v.val) + 2)
    mode := fun v => a (col (G+1+v.val) + 3) == 1
    primes := primeTable p (N+1)
    index := fun i => p (i+1)
    label := fun q => a (col (index q))
    width := fun i => a (line i+4)
    forward := fun i k =>
      let off := a (line i+5) + 2*k.val
      (toQ (a off), a (off+1))
    back := fun q k => a (rev (index q) k + 1) }

def data (a p : Words) :=
  unpack a p (a 0 - 1) (a 1 - 1) (a 2 - 1) (a 3 - 1)

def verify (a p : Words) : Bool := (data a p).check

/-- Printable base-85 words, low digit first, in chunks of 2^22 words. -/
@[inline] def digit (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then b[i].toNat - 33 else 0

def word (chunks : Array ByteArray) (i : Nat) : Nat :=
  if h : i / 4194304 < chunks.size then
    let b := chunks[i / 4194304]
    let k := 5*(i % 4194304)
    digit b k + 85*(digit b (k+1) + 85*(digit b (k+2) + 85*(digit b (k+3)
      + 85*digit b (k+4))))
  else 0

def checkText (a p : Array String) : Bool :=
  verify (word (a.map String.toUTF8)) (word (p.map String.toUTF8))

end Sigma4.Packed
