import DedekindCompute

/-!
# The memoised count on classes of points (no Mathlib)

All sets that occur are unions of orbits of the generators, so a set is stored with one bit for each orbit
instead of one bit for each point. How the classes are found is not trusted: `mkC` checks what is needed.
-/

namespace Dedekind

@[specialize] def orLoop (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | m + 1, i, acc => orLoop f m (i + 1) (acc ||| f i)

/-- `f 0 ||| … ||| f (n-1)` -/
@[inline] def orTo (n : Nat) (f : Nat → Nat) : Nat := orLoop f n 0 0

/-- the set `{c < V | q c}` as a number -/
def classMask (V : Nat) (q : Nat → Bool) : Nat := orTo V fun c => if q c then 1 <<< c else 0

/-- a set of at most 256 classes -/
structure W4 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving DecidableEq

instance : Inhabited W4 := ⟨⟨0, 0, 0, 0⟩⟩

namespace W4

def word (s : W4) (k : Nat) : UInt64 :=
  if k = 0 then s.a else if k = 1 then s.b else if k = 2 then s.c else if k = 3 then s.d else 0

/-- is class `i` in the set? -/
def bit (s : W4) (i : Nat) : Bool := (s.word (i / 64)).toNat.testBit (i % 64)

@[inline] def or (s t : W4) : W4 := ⟨s.a ||| t.a, s.b ||| t.b, s.c ||| t.c, s.d ||| t.d⟩

/-- `s \ r` -/
@[inline] def diff (s r : W4) : W4 :=
  ⟨s.a ^^^ (s.a &&& r.a), s.b ^^^ (s.b &&& r.b), s.c ^^^ (s.c &&& r.c), s.d ^^^ (s.d &&& r.d)⟩

def ofNat (m : Nat) : W4 :=
  ⟨m.toUInt64, (m >>> 64).toUInt64, (m >>> 128).toUInt64, (m >>> 192).toUInt64⟩

@[inline] def isZero (s : W4) : Bool := s.a == 0 && s.b == 0 && s.c == 0 && s.d == 0

@[inline] def lt (s t : W4) : Bool :=
  if s.d != t.d then decide (s.d < t.d) else if s.c != t.c then decide (s.c < t.c)
  else if s.b != t.b then decide (s.b < t.b) else decide (s.a < t.a)

/-- the last class of a nonempty set (checked where it is used) -/
@[inline] def top (s : W4) : Nat :=
  if s.d != 0 then 192 + s.d.log2.toNat else if s.c != 0 then 128 + s.c.log2.toNat
  else if s.b != 0 then 64 + s.b.log2.toNat else s.a.log2.toNat

@[inline] def mix (h x : UInt64) : UInt64 :=
  let h := (h ^^^ x) * 0xff51afd7ed558ccd
  h ^^^ (h >>> 32)

@[inline] def hash4 (s : W4) : UInt64 := mix (mix (mix (mix 0x9e3779b97f4a7c15 s.a) s.b) s.c) s.d

end W4

abbrev hashW : Hashable W4 := ⟨W4.hash4⟩
abbrev MemoW := @Std.HashMap W4 Nat instBEqOfDecidableEq hashW

/-- tables for `s ↦ {c < V | π c ∈ s}`: entry `256 * b + w` is for the value `w` of byte `b` of `s` -/
def permTab (V : Nat) (π : Nat → Nat) : Array W4 :=
  Array.ofFn (n := 8192) fun i =>
    W4.ofNat (classMask V fun c => π c / 8 == i.1 / 256 && (i.1 % 256).testBit (π c % 8))

/-- add the images of the lowest `m` bytes of `w`; `b` is the offset of the table -/
def orWord (t : Array W4) : Nat → Nat → UInt64 → W4 → W4
  | 0, _, _, acc => acc
  | m + 1, b, w, acc => orWord t m (b + 256) (w >>> 8) (acc.or t[b + (w &&& 255).toNat]!)

def applyT (t : Array W4) (s : W4) : W4 :=
  orWord t 8 6144 s.d (orWord t 8 4096 s.c (orWord t 8 2048 s.b (orWord t 8 0 s.a ⟨0, 0, 0, 0⟩)))

structure CTab where
  V : Nat
  cls : Array Nat
  rep : Array Nat
  r1 : Array W4
  r0 : Array W4
  bad1 : Array Bool
  bad0 : Array Bool

instance : Inhabited CTab := ⟨⟨0, #[], #[], #[], #[], #[], #[]⟩⟩

/-- the largest point of the orbit of every point (untrusted) -/
def orbMax (n : Nat) (gens : Gens) : Array Nat := Id.run do
  let ts := gens.map fun g => Array.ofFn (n := 2 ^ n) fun x =>
    let y := g.1.foldl (fun x t => swapP t.1 t.2 x) x.1
    if g.2 then y ^^^ (2 ^ n - 1) else y
  let mut a := Array.range (2 ^ n)
  for _ in [0:2 ^ n] do
    let mut ch := false
    for t in ts do
      for x in [0:2 ^ n] do
        let y := t[x]!
        let m := max a[x]! a[y]!
        if a[x]! != m || a[y]! != m then
          a := (a.set! x m).set! y m
          ch := true
    if !ch then break
  return a

def rowOk (n : Nat) (as : List Act) (T : CTab) (p : Nat) : Bool :=
  decide (T.rep[p]! < 2 ^ n) && T.cls[T.rep[p]!]! == p &&
  match mkRow n as T.rep[p]! with
  | none => false
  | some r => r.bad1 == T.bad1[p]! && r.bad0 == T.bad0[p]! &&
    (List.range (2 ^ n)).all fun x =>
      r.r1.testBit x == T.r1[p]!.bit T.cls[x]! && r.r0.testBit x == T.r0[p]!.bit T.cls[x]!

def CTab.ok (n : Nat) (gens : Gens) (T : CTab) : Bool :=
  let as := acts n gens
  decide (T.V ≤ 256) && ((List.range (2 ^ n)).all fun x => decide (T.cls[x]! < T.V)) && (List.range T.V).all (rowOk n as T)

/-- the tables (untrusted; `CTab.ok` checks them) -/
def mkCTab (n : Nat) (gens : Gens) : CTab :=
  let a := orbMax n gens
  let rep := ((List.range (2 ^ n)).filter fun x => a[x]! == x).toArray
  let V := rep.size
  let pos := Id.run do
    let mut p := Array.replicate (2 ^ n) 0
    for i in [0:V] do p := p.set! rep[i]! i
    return p
  let cls := a.map fun m => pos[m]!
  let as := acts n gens
  let rows := rep.map fun x => (mkRow n as x).getD default
  let co (r : Nat) := W4.ofNat <| classMask V fun c => r.testBit rep[c]!
  ⟨V, cls, rep, rows.map fun r => co r.r1, rows.map fun r => co r.r0, rows.map (·.bad1), rows.map (·.bad0)⟩

/-- the point map of a symmetry step -/
def stepPt (n : Nat) : SymStep → Nat → Nat
  | none, x => x ^^^ (2 ^ n - 1)
  | some w, x => w.foldr (fun t x => swapP t.1 t.2 x) x

def stepPi (n : Nat) (T : CTab) (s : SymStep) : Array Nat :=
  Array.ofFn (n := T.V) fun c => T.cls[stepPt n s T.rep[c.1]!]!

/-- the step permutes the classes -/
def piOk (n : Nat) (T : CTab) (s : SymStep) : Bool :=
  let π := stepPi n T s
  (List.range (2 ^ n)).all fun x => π[T.cls[x]!]! == T.cls[stepPt n s x]!

def walkC : List (Array W4) → W4 → W4 → W4
  | [], _, b => b
  | t :: sy, c, b => let c' := applyT t c; walkC sy c' (if c'.lt b then c' else b)

/-- the memoised recursion on classes, always branching on the last class of the set -/
def cntC (ts : List (Array W4)) (T : CTab) : Nat → W4 → MemoW → Option (Nat × MemoW)
  | 0, _, _ => none
  | k+1, s0, m =>
    if s0.isZero then some (1, m) else
    let s := walkC ts s0 s0
    match m[s]? with
    | some v => some (v, m)
    | none =>
      let p := s.top
      if s.bit p && decide (p < T.V) then
        match (if T.bad1[p]! then some (0, m) else cntC ts T k (s.diff T.r1[p]!) m) with
        | none => none
        | some (v1, m1) =>
          match (if T.bad0[p]! then some (0, m1) else cntC ts T k (s.diff T.r0[p]!) m1) with
          | none => none
          | some (v0, m0) => some (v1 + v0, m0.insert s (v1 + v0))
      else none

def countC (n : Nat) (gens : Gens) (sy : List SymStep) : Option Nat :=
  let T := mkCTab n gens
  if gensOk n gens && T.ok n gens && sy.all (fun s => stepOk n gens s && piOk n T s) then
    let ts := sy.map fun s => let π := stepPi n T s; permTab T.V fun c => π[c]!
    (cntC ts T (T.V + 1) (W4.ofNat (classMask T.V fun _ => true))
      (@Std.HashMap.emptyWithCapacity W4 Nat _ hashW 1024)).map Prod.fst
  else none

end Dedekind
