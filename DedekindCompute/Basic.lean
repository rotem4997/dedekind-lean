import Std.Data.HashMap

/-!
# The executable part (no Mathlib)

A point of the `n`-cube is a natural number `< 2^n`; a set of points is a natural number
`< 2^(2^n)`. The correctness proofs are in `Dedekind.Mask`, `Dedekind.Reach`, `Dedekind.Count`.

A *generator* is a word of coordinate transpositions together with a bit `d`; `d = true` means that
the permutation is followed by the duality `f ↦ ¬ f (¬ ·)`.
-/

namespace Dedekind

abbrev Gens := List (List (Nat × Nat) × Bool)

/-- the full mask on the `n`-cube -/
def fullM (n : Nat) : Nat := 2 ^ 2 ^ n - 1

/-- mask of the points `x < 2^n` whose bit `b` is `0` -/
def zM : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, b => if b = n then fullM n else zM n b ||| (zM n b <<< 2 ^ n)

/-- translate a mask by `x ↦ x ^^^ 2^b` -/
def flipM (n b A : Nat) : Nat := ((A &&& zM n b) <<< 2^b) ||| ((A >>> 2^b) &&& zM n b)

/-- points whose upper/lower cover in direction `b` lies in `A`, added to `A` -/
def upM (n b A : Nat) : Nat := A ||| ((A &&& zM n b) <<< 2^b)
def dnM (n b A : Nat) : Nat := A ||| ((A >>> 2^b) &&& zM n b)

/-- translate by the all-ones point: `x ↦ ¬x` -/
def negAuxM (n : Nat) : Nat → Nat → Nat
  | 0, A => A
  | k+1, A => negAuxM n k (flipM n k A)

def negM (n A : Nat) : Nat := negAuxM n n A

/-- exchange coordinates `i` and `j` of a point -/
def swapP (i j x : Nat) : Nat := if x.testBit i = x.testBit j then x else x ^^^ 2^i ^^^ 2^j

def swapM (n i j A : Nat) : Nat :=
  let B := A &&& (zM n i ^^^ zM n j)
  (A ^^^ B) ||| flipM n i (flipM n j B)

inductive Act where
  | up (b : Nat)
  | gen (w : List (Nat × Nat)) (d : Bool)
  deriving DecidableEq, Repr

def wM (n : Nat) (w : List (Nat × Nat)) (A : Nat) : Nat := w.foldl (fun A t => swapM n t.1 t.2 A) A

/-- a set of literals: mask of points forced to `true`, mask of points forced to `false` -/
structure LSet where
  T : Nat
  F : Nat
  deriving DecidableEq, Repr

def Act.app (n : Nat) : Act → LSet → LSet
  | .up b, s => ⟨upM n b s.T, dnM n b s.F⟩
  | .gen w false, s => ⟨s.T ||| wM n w s.T, s.F ||| wM n w s.F⟩
  | .gen w true, s => ⟨s.T ||| negM n (wM n w s.F), s.F ||| negM n (wM n w s.T)⟩

/-- all steps: covering relations, generators and their inverses -/
def acts (n : Nat) (gens : List (List (Nat × Nat) × Bool)) : List Act :=
  (List.range n).map Act.up ++ gens.map (fun g => Act.gen g.1 g.2) ++ gens.map (fun g => Act.gen g.1.reverse g.2)

def gensOk (n : Nat) (gens : List (List (Nat × Nat) × Bool)) : Bool :=
  gens.all fun g => g.1.all fun t => decide (t.1 < n) && decide (t.2 < n)

def sweep (n : Nat) (as : List Act) (s : LSet) : LSet := as.foldl (fun s a => a.app n s) s

def sat (n : Nat) (as : List Act) : Nat → LSet → LSet
  | 0, s => s
  | k+1, s => let s' := sweep n as s; if s' = s then s else sat n as k s'

def closed (n : Nat) (as : List Act) (s : LSet) : Bool := as.all fun a => decide (a.app n s = s)

def lit (l : Nat × Bool) : LSet := if l.2 then ⟨2^l.1, 0⟩ else ⟨0, 2^l.1⟩

/-- what happens when `f x` is set: forced points and contradiction flags -/
structure Row where
  r1 : Nat
  bad1 : Bool
  r0 : Nat
  bad0 : Bool
  deriving Repr

instance : Inhabited Row := ⟨⟨0, true, 0, true⟩⟩

/-- row of the table, or `none` if the fuel did not suffice -/
def mkRow (n : Nat) (as : List Act) (x : Nat) : Option Row :=
  let s1 := sat n as 1000 (lit (x, true))
  let s0 := sat n as 1000 (lit (x, false))
  if closed n as s1 && closed n as s0 then
    some ⟨s1.T ||| s1.F, s1.F.testBit x, s0.T ||| s0.F, s0.T.testBit x⟩
  else none

def diffM (S R : Nat) : Nat := S ^^^ (S &&& R)

/-- the default hash of `Nat` only looks at the low 64 bits, which is useless for masks -/
abbrev maskHash : Hashable Nat := ⟨fun n => (n % 2305843009213693951).toUInt64⟩

abbrev Memo := @Std.HashMap Nat Nat instBEqOfDecidableEq maskHash

/-- the memoised recursion; `piv` proposes the point to branch on -/
def cnt (n : Nat) (tab : Array (Option Row)) (piv : Nat → Nat) : Nat → Nat → Memo → Option (Nat × Memo)
  | 0, _, _ => none
  | k+1, S, m =>
    if S = 0 then some (1, m) else
    match m[S]? with
    | some v => some (v, m)
    | none =>
      let p := piv S
      if S.testBit p then
        match tab[p]? with
        | some (some r) =>
          match (if r.bad1 then some (0, m) else cnt n tab piv k (diffM S r.r1) m) with
          | none => none
          | some (v1, m1) =>
            match (if r.bad0 then some (0, m1) else cnt n tab piv k (diffM S r.r0) m1) with
            | none => none
            | some (v0, m0) => some (v1 + v0, m0.insert S (v1 + v0))
        | _ => none
      else none

def mkTab (n : Nat) (gens : Gens) : Array (Option Row) :=
  let as := acts n gens
  (Array.range (2^n)).map (mkRow n as)

/-- highest point of a set -/
def pivHigh (S : Nat) : Nat := S.log2
/-- lowest point of a set -/
def pivLow (S : Nat) : Nat := (S ^^^ (S &&& (S - 1))).log2

def countWith (n : Nat) (gens : Gens) (piv : Nat → Nat) : Option Nat :=
  if gensOk n gens then (cnt n (mkTab n gens) piv (2^n + 1) (fullM n) (@Std.HashMap.emptyWithCapacity Nat Nat _ maskHash 1024)).map Prod.fst else none

/-- a transposition of coordinates `i > j` as a delta swap: `(i, 2^i - 2^j, mask)` -/
def prepSwap (n : Nat) (t : Nat × Nat) : Nat × Nat :=
  let i := max t.1 t.2
  let j := min t.1 t.2
  if i = j then (0, 0) else (2^i - 2^j, zM n i ^^^ (zM n i &&& zM n j))

def dswap (t : Nat × Nat) (A : Nat) : Nat :=
  let u := ((A >>> t.1) ^^^ A) &&& t.2
  A ^^^ u ^^^ (u <<< t.1)

def wMF (w : List (Nat × Nat)) (A : Nat) : Nat := w.foldl (fun A t => dswap t A) A

def prepSym (n : Nat) (sy : List (List (Nat × Nat))) : List (List (Nat × Nat)) := sy.map (·.map (prepSwap n))

/-- one pass of replacing `S` by a smaller image under a listed coordinate symmetry -/
def redPass (sy : List (List (Nat × Nat))) (S : Nat) : Nat :=
  sy.foldl (fun S w => let S' := wMF w S; if S' < S then S' else S) S

def redGreedy (sy : List (List (Nat × Nat))) : Nat → Nat → Nat
  | 0, S => S
  | k+1, S => let S' := redPass sy S; if S' = S then S else redGreedy sy k S'

/-- apply the symmetries one after the other and keep the smallest image seen -/
def redPath : List (List (Nat × Nat)) → Nat → Nat → Nat
  | [], _, b => b
  | w :: sy, c, b => let c' := wMF w c; redPath sy c' (if c' < b then c' else b)

def red (path : Bool) (sy : List (List (Nat × Nat))) (S : Nat) : Nat :=
  if path then redPath sy S S else redGreedy sy 1000 S

/-- the memoised recursion up to symmetry; every set is first replaced by a symmetric image -/
def cntS (path : Bool) (sy : List (List (Nat × Nat))) (tab : Array (Option Row)) (piv : Nat → Nat) :
    Nat → Nat → Memo → Option (Nat × Memo)
  | 0, _, _ => none
  | k+1, S0, m =>
    if S0 = 0 then some (1, m) else
    let S := red path sy S0
    match m[S]? with
    | some v => some (v, m)
    | none =>
      let p := piv S
      if S.testBit p then
        match tab[p]? with
        | some (some r) =>
          match (if r.bad1 then some (0, m) else cntS path sy tab piv k (diffM S r.r1) m) with
          | none => none
          | some (v1, m1) =>
            match (if r.bad0 then some (0, m1) else cntS path sy tab piv k (diffM S r.r0) m1) with
            | none => none
            | some (v0, m0) => some (v1 + v0, m0.insert S (v1 + v0))
        | _ => none
      else none

/-- the image of index `j` under a permutation word -/
def symIdx (w : List (Nat × Nat)) (j : Nat) : Nat :=
  w.foldr (fun t j => if j = t.1 then t.2 else if j = t.2 then t.1 else j) j

/-- `w` permutes the generators by conjugation -/
def symOk (n : Nat) (gens : Gens) (w : List (Nat × Nat)) : Bool :=
  w.all (fun t => decide (t.1 < n) && decide (t.2 < n)) &&
  gens.all fun g => gens.any fun g' => g'.2 == g.2 &&
    (List.range n).all fun k => symIdx g.1 (symIdx w k) == symIdx w (symIdx g'.1 k)

def countSym (n : Nat) (gens : Gens) (sy : List (List (Nat × Nat))) (piv : Nat → Nat) (path : Bool := false) : Option Nat :=
  if gensOk n gens && sy.all (symOk n gens) then
    (cntS path (prepSym n sy) (mkTab n gens) piv (2^n + 1) (fullM n) (@Std.HashMap.emptyWithCapacity Nat Nat _ maskHash 1024)).map Prod.fst
  else none

end Dedekind
