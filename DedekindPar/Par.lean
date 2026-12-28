import DedekindSplit

/-!
# The memoised count in pieces (no Mathlib)

`cntD` keeps every value it finds, so a heavy count runs out of memory.  Here the large sets are opened first, only to
collect the sets with fewer than `S0` classes that they lead to (`pieces`; this list is not trusted).  Each piece is then
counted by `cntD` with a memo that is dropped when it gets large, and then `cntD` runs from the top with these values as its memo.
-/

namespace Dedekind

abbrev SetV := @Std.HashSet W6 instBEqOfDecidableEq hashV

def emptyMemo : MemoV := @Std.HashMap.emptyWithCapacity W6 Nat _ hashV 1024

/-- open the sets with at least `S0` classes; the smaller ones that appear are collected -/
def expand (nf : W6 → W6) (T : DTab) (S0 : UInt64) : Nat → Bool → W6 → SetV × Array W6 → SetV × Array W6
  | 0, _, _, st => st
  | k+1, false, s, st =>
    if s.isZero then st else
    let o := T.one[s.top]!.and s
    match comp T s 400 o.a o.b o.c o.d o.e o.f o.a o.b o.c o.d o.e o.f with
    | none => st
    | some c =>
      let r := s.diff c
      let st := expand nf T S0 k true c st
      if r.isZero then st else expand nf T S0 k false r st
  | k+1, true, s0, (seen, out) =>
    let s := nf s0
    if seen.contains s then (seen, out) else
    let seen := seen.insert s
    if s.size < S0 then (seen, out.push s) else
    let p := pick T s 400 s.a s.b s.c s.d s.e s.f 0 s.top
    let st := if T.bad1[p]! then (seen, out) else expand nf T S0 k false (s.diff T.r1[p]!) (seen, out)
    if T.bad0[p]! then st else expand nf T S0 k false (s.diff T.r0[p]!) st

/-- count the pieces; they share a memo `m`, which is dropped when it has more than `lim` entries, `M` keeps the results -/
def countPieces (nf : W6 → W6) (T : DTab) (k lim : Nat) : List W6 → MemoV → MemoV → MemoV
  | [], _, M => M
  | s :: l, m, M =>
    match cntD nf T k true s (if m.size > lim then emptyMemo else m) with
    | none => countPieces nf T k lim l emptyMemo M
    | some (v, m') => countPieces nf T k lim l m' (M.insert s v)

def fullC (T : DTab) : W6 := W6.ofNat (classMask T.V fun _ => true)

/-- the count modulo `2 ^ 30`, in pieces with fewer than `S0` classes -/
def countP (n : Nat) (gens : Gens) (sy : List SymStep) (S0 : UInt64) (lim : Nat) : Option Nat :=
  let T := mkDTab n gens
  if gensOk n gens && T.ok n gens && sy.all (fun s => stepOk n gens s && piOk6 n T s) then
    let ts := sy.map fun s => let π := stepPi6 n T s; permTab6 T.V fun c => π[c]!
    let k := 2 * T.V + 2
    let ps := (expand (normS ts) T S0 k false (fullC T) (@Std.HashSet.emptyWithCapacity W6 _ hashV 1024, #[])).2.toList
    (cntD (normS ts) T k false (fullC T) (countPieces (normS ts) T k lim ps emptyMemo emptyMemo)).map Prod.fst
  else none

end Dedekind
