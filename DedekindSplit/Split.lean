import DedekindFast

/-!
# A memoised count on classes that splits into independent components (no Mathlib)

Like `cntC`, but sets have up to 384 classes, a set is split into parts without implications between them (the counts
multiply), and values are kept modulo `2 ^ 30` so that they are small machine numbers.
Neither the split nor the choice of the branching class is trusted.
-/

namespace Dedekind

structure W6 where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  deriving DecidableEq

instance : Inhabited W6 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

namespace W6

def word (s : W6) (k : Nat) : UInt64 :=
  if k = 0 then s.a else if k = 1 then s.b else if k = 2 then s.c else if k = 3 then s.d else if k = 4 then s.e
  else if k = 5 then s.f else 0

def bit (s : W6) (i : Nat) : Bool := (s.word (i / 64)).toNat.testBit (i % 64)

@[inline] def or (s t : W6) : W6 :=
  ⟨s.a ||| t.a, s.b ||| t.b, s.c ||| t.c, s.d ||| t.d, s.e ||| t.e, s.f ||| t.f⟩

@[inline] def and (s t : W6) : W6 :=
  ⟨s.a &&& t.a, s.b &&& t.b, s.c &&& t.c, s.d &&& t.d, s.e &&& t.e, s.f &&& t.f⟩

@[inline] def diff (s r : W6) : W6 :=
  ⟨s.a ^^^ (s.a &&& r.a), s.b ^^^ (s.b &&& r.b), s.c ^^^ (s.c &&& r.c), s.d ^^^ (s.d &&& r.d),
    s.e ^^^ (s.e &&& r.e), s.f ^^^ (s.f &&& r.f)⟩

def ofNat (m : Nat) : W6 :=
  ⟨m.toUInt64, (m >>> 64).toUInt64, (m >>> 128).toUInt64, (m >>> 192).toUInt64, (m >>> 256).toUInt64,
    (m >>> 320).toUInt64⟩

@[inline] def isZero (s : W6) : Bool := s.a == 0 && s.b == 0 && s.c == 0 && s.d == 0 && s.e == 0 && s.f == 0

@[inline] def lt (s t : W6) : Bool :=
  if s.f != t.f then decide (s.f < t.f) else if s.e != t.e then decide (s.e < t.e)
  else if s.d != t.d then decide (s.d < t.d) else if s.c != t.c then decide (s.c < t.c)
  else if s.b != t.b then decide (s.b < t.b) else decide (s.a < t.a)

@[inline] def top (s : W6) : Nat :=
  if s.f != 0 then 320 + s.f.log2.toNat else if s.e != 0 then 256 + s.e.log2.toNat
  else if s.d != 0 then 192 + s.d.log2.toNat else if s.c != 0 then 128 + s.c.log2.toNat
  else if s.b != 0 then 64 + s.b.log2.toNat else s.a.log2.toNat

@[inline] def hash6 (s : W6) : UInt64 :=
  W4.mix (W4.mix (W4.mix (W4.mix (W4.mix (W4.mix 0x9e3779b97f4a7c15 s.a) s.b) s.c) s.d) s.e) s.f

@[inline] def pop64 (x : UInt64) : UInt64 :=
  let x1 : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x2 : UInt64 := (x1 &&& (0x3333333333333333 : UInt64)) + ((x1 >>> 2) &&& (0x3333333333333333 : UInt64))
  let x3 : UInt64 := (x2 + (x2 >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x3 * (0x0101010101010101 : UInt64)) >>> 56

/-- the size of `s ∩ t` -/
@[inline] def meet (s t : W6) : UInt64 :=
  pop64 (s.a &&& t.a) + pop64 (s.b &&& t.b) + pop64 (s.c &&& t.c) + pop64 (s.d &&& t.d) + pop64 (s.e &&& t.e) +
    pop64 (s.f &&& t.f)

/-- the size of `s` -/
@[inline] def size (s : W6) : UInt64 := s.meet s

end W6

abbrev hashV : Hashable W6 := ⟨W6.hash6⟩
abbrev MemoV := @Std.HashMap W6 Nat instBEqOfDecidableEq hashV

/-- tables for `s ↦ {c < V | π c ∈ s}`: entry `256 * b + w` is for the value `w` of byte `b` of `s` -/
def permTab6 (V : Nat) (π : Nat → Nat) : Array W6 :=
  Array.ofFn (n := 12288) fun i =>
    W6.ofNat (classMask V fun c => π c / 8 == i.1 / 256 && (i.1 % 256).testBit (π c % 8))

/-- add the images of the lowest `m` bytes of `w`; `b` is the offset of the table (the set is passed in six words) -/
def orWord6 (t : Array W6) : Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → W6
  | 0, _, _, x0, x1, x2, x3, x4, x5 => ⟨x0, x1, x2, x3, x4, x5⟩
  | m + 1, b, w, x0, x1, x2, x3, x4, x5 =>
    let y := t[b + (w &&& 255).toNat]!
    orWord6 t m (b + 256) (w >>> 8) (x0 ||| y.a) (x1 ||| y.b) (x2 ||| y.c) (x3 ||| y.d) (x4 ||| y.e) (x5 ||| y.f)

@[inline] def orW (t : Array W6) (b : Nat) (w : UInt64) (s : W6) : W6 := orWord6 t 8 b w s.a s.b s.c s.d s.e s.f

def applyT6 (t : Array W6) (s : W6) : W6 :=
  orW t 10240 s.f (orW t 8192 s.e (orW t 6144 s.d (orW t 4096 s.c
    (orW t 2048 s.b (orW t 0 s.a ⟨0, 0, 0, 0, 0, 0⟩)))))

structure DTab where
  V : Nat
  cls : Array Nat
  rep : Array Nat
  r1 : Array W6
  r0 : Array W6
  bad1 : Array Bool
  bad0 : Array Bool
  /-- `adj[p]`: the classes joined to `p` by an implication -/
  adj : Array W6
  /-- `one[p] = {p}` -/
  one : Array W6

instance : Inhabited DTab := ⟨⟨0, #[], #[], #[], #[], #[], #[], #[], #[]⟩⟩

def rowOk6 (n : Nat) (as : List Act) (T : DTab) (p : Nat) : Bool :=
  decide (T.rep[p]! < 2 ^ n) && T.cls[T.rep[p]!]! == p &&
  match mkRow n as T.rep[p]! with
  | none => false
  | some r => r.bad1 == T.bad1[p]! && r.bad0 == T.bad0[p]! &&
    (List.range (2 ^ n)).all fun x =>
      r.r1.testBit x == T.r1[p]!.bit T.cls[x]! && r.r0.testBit x == T.r0[p]!.bit T.cls[x]!

/-- `adj[p]` contains the classes that are forced by a value at `p`, and `one[p]` has no other class than `p` -/
def adjOk (T : DTab) : Bool :=
  T.one.size == T.V && (List.range T.V).all fun p => (List.range T.V).all fun q =>
    (!(T.r1[p]!.bit q || T.r0[p]!.bit q) || T.adj[p]!.bit q) && (!T.one[p]!.bit q || p == q)

def DTab.ok (n : Nat) (gens : Gens) (T : DTab) : Bool :=
  let as := acts n gens
  decide (T.V ≤ 384) && ((List.range (2 ^ n)).all fun x => decide (T.cls[x]! < T.V)) &&
    (List.range T.V).all (rowOk6 n as T) && adjOk T

/-- the tables (untrusted; `DTab.ok` checks them) -/
def mkDTab (n : Nat) (gens : Gens) : DTab :=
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
  let co (r : Nat) := W6.ofNat <| classMask V fun c => r.testBit rep[c]!
  let r1 := rows.map fun r => co r.r1
  let r0 := rows.map fun r => co r.r0
  let adj := Array.ofFn (n := V) fun p => W6.ofNat <| classMask V fun q =>
    r1[p.1]!.bit q || r0[p.1]!.bit q || r1[q]!.bit p.1 || r0[q]!.bit p.1
  ⟨V, cls, rep, r1, r0, rows.map (·.bad1), rows.map (·.bad0), adj,
    Array.ofFn (n := V) fun p => W6.ofNat (1 <<< p.1)⟩

def stepPi6 (n : Nat) (T : DTab) (s : SymStep) : Array Nat :=
  Array.ofFn (n := T.V) fun c => T.cls[stepPt n s T.rep[c.1]!]!

def piOk6 (n : Nat) (T : DTab) (s : SymStep) : Bool :=
  let π := stepPi6 n T s
  (List.range (2 ^ n)).all fun x => π[T.cls[x]!]! == T.cls[stepPt n s x]!

def walk6 : List (Array W6) → W6 → W6 → W6
  | [], _, b => b
  | t :: sy, c, b => let c' := applyT6 t b; walk6 sy c (if c'.lt b then c' else b)

/-- symmetries do not pay for small sets, and most sets are small -/
def normS (ts : List (Array W6)) (s : W6) : W6 := if s.size < 64 then s else walk6 ts s s

/-- grow `c` inside `s`: the neighbours in `s` of a class of `c` that is not in `f` are in `c`.
Stops when `c` is all of `s` or `f` is empty.  Sets are passed in six words. -/
def comp (T : DTab) (s : W6) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 →
    UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Option W6
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => none
  | k + 1, c0, c1, c2, c3, c4, c5, f0, f1, f2, f3, f4, f5 =>
    let c : W6 := ⟨c0, c1, c2, c3, c4, c5⟩
    let f : W6 := ⟨f0, f1, f2, f3, f4, f5⟩
    if f.isZero || (s.diff c).isZero then some ⟨c0, c1, c2, c3, c4, c5⟩ else
    let p := f.top
    let a := T.adj[p]!
    let o := T.one[p]!
    let n := (a.and s).diff c
    let c' := c.or n
    let f' := (f.diff o).or n
    comp T s k c'.a c'.b c'.c c'.d c'.e c'.f f'.a f'.b f'.c f'.d f'.e f'.f

/-- the class of `s` with the most neighbours in `s` -/
def pick (T : DTab) (s : W6) : Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Nat → Nat
  | 0, _, _, _, _, _, _, _, b => b
  | k + 1, t0, t1, t2, t3, t4, t5, m, b =>
    let t : W6 := ⟨t0, t1, t2, t3, t4, t5⟩
    if t.isZero then b else
    let p := t.top
    let d := T.adj[p]!.meet s
    let t' := t.diff T.one[p]!
    if m < d then pick T s k t'.a t'.b t'.c t'.d t'.e t'.f d p else pick T s k t'.a t'.b t'.c t'.d t'.e t'.f m b

abbrev modV : Nat := 1073741824

/-- the recursion: `conn = false` splits off one component, `conn = true` branches -/
def cntD (nf : W6 → W6) (T : DTab) : Nat → Bool → W6 → MemoV → Option (Nat × MemoV)
  | 0, _, _, _ => none
  | k+1, false, s, m =>
    if s.isZero then some (1, m) else
    let o := T.one[s.top]!.and s
    match comp T s 400 o.a o.b o.c o.d o.e o.f o.a o.b o.c o.d o.e o.f with
    | none => none
    | some c =>
      let r := s.diff c
      match cntD nf T k true c m with
      | none => none
      | some (v, m) =>
        if r.isZero || v == 0 then some (v, m) else
        match cntD nf T k false r m with
        | none => none
        | some (w, m) => some (v * w % modV, m)
  | k+1, true, s0, m =>
    let s := nf s0
    match m[s]? with
    | some v => some (v, m)
    | none =>
      let p := pick T s 400 s.a s.b s.c s.d s.e s.f 0 s.top
      if s.bit p && decide (p < T.V) then
        match (if T.bad1[p]! then some (0, m) else cntD nf T k false (s.diff T.r1[p]!) m) with
        | none => none
        | some (v1, m1) =>
          match (if T.bad0[p]! then some (0, m1) else cntD nf T k false (s.diff T.r0[p]!) m1) with
          | none => none
          | some (v0, m0) => let v := (v1 + v0) % modV; some (v, m0.insert s v)
      else none

/-- the count modulo `2 ^ 30` -/
def countD (n : Nat) (gens : Gens) (sy : List SymStep) : Option Nat :=
  let T := mkDTab n gens
  if gensOk n gens && T.ok n gens && sy.all (fun s => stepOk n gens s && piOk6 n T s) then
    let ts := sy.map fun s => let π := stepPi6 n T s; permTab6 T.V fun c => π[c]!
    (cntD (normS ts) T (2 * T.V + 2) false (W6.ofNat (classMask T.V fun _ => true))
      (@Std.HashMap.emptyWithCapacity W6 Nat _ hashV 1024)).map Prod.fst
  else none

end Dedekind
