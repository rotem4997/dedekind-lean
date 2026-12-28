import DedekindHalf

/-!
# The monotone functions of six variables as a numbered list of 64-bit masks (no Mathlib)

Used for the functions that are invariant under a 3-cycle.  An element with number `t` is the pair `(lo t, hi t)` of functions
of five variables, given by their positions in the list `D`.  Tables of counts are rows of bytes, modulo 243.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the mask with the points `x < k` with `f x` added to `a` -/
def mkM (f : Nat → Bool) : Nat → UInt64 → UInt64
  | 0, a => a
  | k + 1, a => mkM f k (if f k then a ||| ((1 : UInt64) <<< k.toUInt64) else a)

/-- the points with coordinate `i` and without coordinate `j`, at place `8 * i + j` -/
def swT : Array UInt64 := Array.ofFn (n := 64) fun e => mkM (fun x => x.testBit (e.1 / 8) && !x.testBit (e.1 % 8)) 64 0
/-- `2 ^ j - 2 ^ i` -/
def swK : Array UInt64 := Array.ofFn (n := 64) fun e => (2 ^ (e.1 % 8) - 2 ^ (e.1 / 8)).toUInt64

/-- the mask of `f` after exchanging the coordinates `i < j` -/
@[inline] def swM (t : Nat × Nat) (m : UInt64) : UInt64 :=
  let e := 8 * t.1 + t.2
  let a := swT[e]!
  let k := swK[e]!
  (m &&& ~~~(a ||| (a <<< k))) ||| ((m &&& a) <<< k) ||| ((m >>> k) &&& a)

/-- the mask of `f ∘ w`, for words of transpositions `(i, j)` with `i < j` -/
def permM (w : Word) (m : UInt64) : UInt64 := w.foldr swM m

/-- the points without coordinate `b` -/
def nbT : Array UInt64 := Array.ofFn (n := 6) fun b => mkM (fun x => !x.testBit b.1) 64 0
/-- the mask of `x ↦ f (x with coordinate b changed)` -/
@[inline] def flipM (b : Nat) (k : UInt64) (m : UInt64) : UInt64 := let a := nbT[b]!; ((m >>> k) &&& a) ||| ((m &&& a) <<< k)

/-- the mask of the dual function `x ↦ ¬ f (¬ x)` -/
def dualM (m : UInt64) : UInt64 := ~~~(flipM 0 1 (flipM 1 2 (flipM 2 4 (flipM 3 8 (flipM 4 16 (flipM 5 32 m))))))

structure Lt6 where
  D : Array UInt64
  H : Array Nat
  /-- the number of elements -/
  N : Nat
  /-- the number of the pair `(i, j)`, at place `j * D.size + i` -/
  T : Array Nat
  lo : Array Nat
  hi : Array Nat
deriving Inhabited

@[inline] def Lt6.msk (A : Lt6) (t : Nat) : UInt64 := A.D[A.lo[t]!]! ||| (A.D[A.hi[t]!]! <<< (32 : UInt64))

@[inline] def loP (A : Lt6) (m : UInt64) : Nat := posOf A.H (m &&& 0xffffffff)
@[inline] def hiP (A : Lt6) (m : UInt64) : Nat := posOf A.H (m >>> (32 : UInt64))

/-- the number of the element with mask `m` -/
@[inline] def Lt6.idx (A : Lt6) (m : UInt64) : Nat := A.T[hiP A m * A.D.size + loP A m]!

/-- does `f` hold below `n`? -/
@[inline] def pall (n : Nat) (f : Nat → Bool) : Bool := psum n (fun i => if f i then 0 else 1) == 0

/-- all masks are monotone, the halves and their numbers are right, `idx` finds the number of each element, and there are
as many elements as pairs -/
def Lt6.ok (A : Lt6) (N : Nat) : Bool :=
  A.N == N && decide (A.D.size ≤ 8192) &&
  (sumTo A.D.size fun j => sumTo A.D.size fun i => if leB true A.D[i]! A.D[j]! then 1 else 0) == N && pall N fun t =>
    let m := A.msk t
    A.idx m == t && loP A m == A.lo[t]! && hiP A m == A.hi[t]! && decide (A.lo[t]! < A.D.size) && decide (A.hi[t]! < A.D.size) &&
    A.D[A.lo[t]!]! == m &&& 0xffffffff && A.D[A.hi[t]!]! == m >>> (32 : UInt64) &&
    leB true A.D[A.lo[t]!]! A.D[A.hi[t]!]! &&
    (List.range 64).all fun x => !pt m x || (List.range 6).all fun b => x.testBit b || pt m (x ^^^ 2 ^ b)

/-- the masks of the monotone functions of five variables, by size of the number (not trusted) -/
def mkF5 : Array UInt64 :=
  ((List.range 5).foldl (fun S k => S.flatMap fun hi => (S.filter fun lo => lo &&& hi == lo).map fun lo =>
    lo ||| (hi <<< (2 ^ k).toUInt64)) #[0, 1]).qsort (· < ·)

/-- the list of all elements, those with a small key first (not trusted) -/
def mkLt (nk : Nat) (key : Lt6 → UInt64 → Nat) : Lt6 := Id.run do
  let D := mkF5
  let H := mkH D
  let n := D.size
  let mut T := Array.replicate (n * n) 0
  let mut lo := Array.emptyWithCapacity 7828354
  let mut hi := Array.emptyWithCapacity 7828354
  for j in [0:n] do
    for i in [0:n] do
      if D[i]! &&& D[j]! == D[i]! then
        T := T.set! (j * n + i) lo.size
        lo := lo.push i
        hi := hi.push j
  let N := lo.size
  let A : Lt6 := ⟨D, H, N, T, lo, hi⟩
  if nk == 0 then return A
  let ky := Array.ofFn (n := N) fun t => key A (A.msk t.1)
  let mut st := Array.replicate (nk + 1) 0
  for k in ky do st := st.modify (k + 1) (· + 1)
  for i in [0:nk] do st := st.set! (i + 1) (st[i + 1]! + st[i]!)
  let mut T' := T
  let mut lo' := Array.replicate N 0
  let mut hi' := Array.replicate N 0
  for t in [0:N] do
    let q := st[ky[t]!]!
    st := st.modify ky[t]! (· + 1)
    lo' := lo'.set! q lo[t]!
    hi' := hi'.set! q hi[t]!
    T' := T'.set! (hi[t]! * n + lo[t]!) q
  return ⟨D, H, N, T', lo', hi'⟩

/-! ### Sums over everything below, modulo 243.  A step `e` adds entry `e % 8192` to entry `e / 8192`. -/

@[inline] def packA (e : Nat) : Nat := e >>> 13
@[inline] def packB (e : Nat) : Nat := e &&& 8191

/-- a row of bytes, modulo 243 -/
@[specialize] def crowGo (f : Nat → Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, a => a
  | k + 1, i, a => crowGo f k (i + 1) (a.push (f i % 243).toUInt8)
@[inline] def crow (n : Nat) (f : Nat → Nat) : ByteArray := crowGo f n 0 (ByteArray.emptyWithCapacity n)

/-- the sum of two bytes, modulo 243 -/
@[inline] def add243 (a b : UInt8) : UInt8 := let c := a.toUInt32 + b.toUInt32; (if c < 243 then c else if c < 486 then c - 243 else c - 486).toUInt8

def runC (s : Array Nat) : Nat → Nat → ByteArray → ByteArray
  | 0, _, v => v
  | k + 1, i, v => let e := s[i]!; runC s k (i + 1) (v.set! (packA e) (add243 (v.get! (packA e)) (v.get! (packB e))))

/-- the steps for the list `X` of masks (not trusted) -/
def mkStC (X : Array UInt64) (pos : UInt64 → Nat) : Array Nat := Id.run do
  let mut s := #[]
  for c in [0:32] do
    let b := (1 : UInt64) <<< (31 - c).toUInt64
    for i in [0:X.size] do
      let m := X[i]!
      if m &&& b != 0 then
        let k := pos (m ^^^ b)
        if k < X.size && X[k]! == m ^^^ b then s := s.push (i * 8192 + k)
  return s

/-- the steps stay inside, go up (down for `b = false`), and send each unit vector to the elements above it (below it for `b = false`) -/
def stOkC (b : Bool) (X : Array UInt64) (s : Array Nat) : Bool :=
  let n := X.size
  (s.all fun e => decide (packA e < n) && decide (packB e < n) && leB b X[packB e]! X[packA e]!) &&
  pall n fun k => let v := runC s s.size 0 (crow n fun x => if x == k then 1 else 0)
    (List.range n).all fun x => bget v x == if leB b X[k]! X[x]! then 1 else 0

def revC (s : Array Nat) : Array Nat := s.reverse.map fun e => packB e * 8192 + packA e

/-- in each of the `r` rows, of length `n`, the sums over everything below -/
def rowC (r n : Nat) (s : Array Nat) (G : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := r) fun j => let g := G[j.1]!; runC s s.size 0 (crow n fun c => bget g c)

def trC (r n : Nat) (G : Array ByteArray) : Array ByteArray := Array.ofFn (n := r) fun j => crow n fun c => bget G[c]! j.1

/-- the sums over everything below, in both places: `r` rows (steps `t`) of length `n` (steps `s`) -/
def zetaC (r n : Nat) (t s : Array Nat) (G : Array ByteArray) : Array ByteArray :=
  trC r n (rowC n r t (trC n r (rowC r n s G)))

end Dedekind.Fold
