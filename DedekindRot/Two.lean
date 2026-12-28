import DedekindRot.Lat

/-!
# Two and three 3-cycles (no Mathlib)

`s` is a word with `s³ = 1`.  The sum `∑ u, ∑ x, A u (u ⊓ c x) * A x (x ⊓ w u)` with `c x = ¬x ⊓ s⁻¹ ¬x` and `w u = ¬(u ⊔ s u)`,
where `A u y` counts `e ≤ e' ≤ u`, `e ≤ z ≤ y` with `e`, `e'` fixed by `s`.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the data that the checks accept or reject; nothing here is trusted -/
structure Dat where
  A : Lt6
  /-- the elements fixed by `s`, and for each element the number of the largest fixed one below it -/
  X : Array Nat
  fl : Array Nat
  /-- the elements with `fl = f` are those from `st f` to `st (f + 1)` -/
  st : Array Nat
  /-- symmetries that keep the fixed elements; `f` goes to `X (Rk (kx f))` by the word `gx f` -/
  Rk : Array Nat
  kx : Array Nat
  gx : Array Nat
  /-- the different values of `c`, and which one each element has -/
  C : Array Nat
  cid : Array Nat
  wd : Array Nat
  /-- representatives in groups with one value of `w` -/
  gw : Array Nat
  gu : Array (Array Nat)
  ru : Array Nat
  gp : Array Nat
  gs : Array Nat
deriving Inhabited

def flM (p : Word) (m : UInt64) : UInt64 := let m1 := permM p m; m &&& m1 &&& permM p m1

def cM (p : Word) (m : UInt64) : UInt64 := let m1 := dualM m; m1 &&& permM p (permM p m1)

def wM (p : Word) (m : UInt64) : UInt64 := dualM (m ||| permM p m)

/-- numbers in the order of first appearance -/
def distinct (N : Nat) (a : Array Nat) : Array Nat × Array Nat := Id.run do
  let mut id := Array.replicate N N
  let mut C := #[]
  let mut r := Array.emptyWithCapacity a.size
  for c in a do
    if id[c]! == N then
      id := id.set! c C.size
      C := C.push c
    r := r.push id[c]!
  return (C, r)

def mkDat (s : Word) (Gc Gn : Array Word) : Dat := Id.run do
  let p := s
  let D := mkF5
  let F := D.foldl (init := (#[] : Array UInt64)) fun S lo => S ++ D.filterMap fun hi =>
    let m := lo ||| (hi <<< (32 : UInt64)); if lo &&& hi == lo && permM p m == m then some m else none
  let hm : Std.HashMap UInt64 Nat := (Array.range F.size).foldl (fun h i => h.insert F[i]! i) {}
  let key := fun m => hm.getD (flM p m) 0
  let A := mkLt F.size fun _ m => key m
  let N := A.N
  let X := F.map A.idx
  let fl := Array.ofFn (n := N) fun t => key (A.msk t.1)
  let mut st := Array.replicate (F.size + 1) 0
  for f in fl do st := st.modify (f + 1) (· + 1)
  for i in [0:F.size] do st := st.set! (i + 1) (st[i + 1]! + st[i]!)
  let gn := Gn
  let mut Rk := #[]
  let mut kx := Array.replicate F.size 0
  let mut gx := Array.replicate F.size 0
  let mut ck : Std.HashMap UInt64 Nat := {}
  for f in [0:F.size] do
    let mut b := F[f]!
    let mut bg := 0
    for g in [0:gn.size] do
      let y := permM gn[g]! F[f]!
      if y < b then b := y; bg := g
    if !ck.contains b then
      ck := ck.insert b Rk.size
      Rk := Rk.push (hm.getD b 0)
    kx := kx.set! f (ck.getD b 0)
    gx := gx.set! f bg
  let (C, cid) := distinct N (Array.ofFn (n := N) fun t => A.idx (cM p (A.msk t.1)))
  let wd := Array.ofFn (n := N) fun t => A.idx (wM p (A.msk t.1))
  let gc := Gc
  -- representatives: the smallest value of `w`, then the smallest element
  let hw := Array.ofFn (n := N) fun t => A.msk wd[t.1]!
  let mut ru := Array.replicate N gc.size
  let mut gp := Array.replicate N 0
  let mut gs := Array.replicate N 0
  let mut pw := Array.replicate N N
  let mut gw := #[]
  let mut gu : Array (Array Nat) := #[]
  for t in [0:N] do
    if ru[t]! == gc.size then
      let m := A.msk t
      -- the orbit, and its member with the smallest `w`
      let o := gc.map fun q => A.idx (permM q m)
      let mut b := o[0]!
      for u in o do if hw[u]! < hw[b]! then b := u
      let w := wd[b]!
      if pw[w]! == N then
        pw := pw.set! w gw.size
        gw := gw.push w
        gu := gu.push #[]
      let q := pw[w]!
      let k := gu[q]!.size
      gu := gu.modify q (·.push b)
      let mb := A.msk b
      for g in [0:gc.size] do
        let u := A.idx (permM gc[g]! mb)
        -- the inverse word is found below; here only the position is stored
        if ru[u]! == gc.size then
          ru := ru.set! u ((Array.range gc.size).foldl (fun a h => if permM gc[h]! (A.msk u) == mb then h else a) 0)
          gp := gp.set! u q
          gs := gs.set! u k
  return ⟨A, X, fl, st, Rk, kx, gx, C, cid, wd, gw, gu, ru, gp, gs⟩

/-- the words are symmetries; those in `Gc` commute with `s` -/
def wordsOk (s : Word) (Gc Gn : Array Word) : Bool :=
  let ok := (List.range 64).all
  let up := fun g : Word => g.all fun t => decide (t.1 < t.2)
  wordOk 6 s && up s && ok (fun x => wQ s (wQ s (wQ s x)) == x) &&
  Gc.all (fun g => wordOk 6 g && up g && ok fun x => wQ g (wQ s x) == wQ s (wQ g x)) &&
  Gn.all fun g => wordOk 6 g && up g && (ok (fun x => wQ g (wQ s x) == wQ s (wQ g x)) || ok fun x => wQ g (wQ s x) == wQ s (wQ s (wQ g x)))

def datOk (N : Nat) (s : Word) (Gc Gn : Array Word) (d : Dat) : Bool :=
  let A := d.A; let p := s; let gc := Gc; let gn := Gn
  A.ok N &&
  -- fixed elements
  (List.range d.X.size).all (fun f => decide (d.X[f]! < N) && permM p (A.msk d.X[f]!) == A.msk d.X[f]! && d.fl[d.X[f]!]! == f &&
    decide (d.kx[f]! < d.Rk.size) && decide (d.gx[f]! < gn.size) && decide (d.Rk[d.kx[f]!]! < d.X.size) &&
    A.idx (permM gn[d.gx[f]!]! (A.msk d.X[f]!)) == d.X[d.Rk[d.kx[f]!]!]!) &&
  d.st[0]! == 0 && d.st[d.X.size]! == N &&
  (List.range d.X.size).all (fun f => decide (d.st[f]! ≤ d.st[f + 1]!) &&
    (List.range (d.st[f + 1]! - d.st[f]!)).all fun k => d.fl[d.st[f]! + k]! == f) &&
  d.C.all (fun c => decide (c < N)) &&
  -- representatives
  (List.range d.gw.size).all (fun q => decide (d.gw[q]! < N) && d.gu[q]!.all fun u => decide (u < N) && A.idx (wM p (A.msk u)) == d.gw[q]!) &&
  pall N fun t =>
    let m := A.msk t
    decide (d.fl[t]! < d.X.size) && d.X[d.fl[t]!]! == A.idx (flM p m) &&
    decide (d.cid[t]! < d.C.size) && d.C[d.cid[t]!]! == A.idx (cM p m) &&
    decide (d.ru[t]! < gc.size) && decide (d.gp[t]! < d.gw.size) && decide (d.gs[t]! < d.gu[d.gp[t]!]!.size) &&
    d.gu[d.gp[t]!]![d.gs[t]!]! == A.idx (permM gc[d.ru[t]!]! m)

/-! ### Tables -/

/-- `∑ e, #{e' : e ≤ e' ≤ m}` over the fixed `e` below the fixed element `k`, for all `k`, modulo 243 -/
def gmT (Y : Array UInt64) (m : UInt64) : Array Nat :=
  let F := Y.size
  let cn := Array.ofFn (n := F) fun a => let y := Y[a.1]!
    if leB true y m then sumTo F fun b => if leB true y Y[b]! && leB true Y[b]! m then 1 else 0 else 0
  Array.ofFn (n := F) fun k => let y := Y[k.1]!; (sumTo F fun a => if leB true Y[a]! y then cn[a]! else 0) % 243

/-- `A (X r) y` for all `y`, modulo 243 -/
def tabA (d : Dat) (Y : Array UInt64) (S : Array Nat) (r : Nat) : ByteArray :=
  let A := d.A; let n := A.D.size
  let gm := gmT Y Y[r]!
  let G := Array.ofFn (n := n) fun j => crow n fun i =>
    if leB true A.D[i]! A.D[j.1]! then gm[d.fl[A.T[j.1 * n + i]!]!]! else 0
  let Z := zetaC n n S S G
  crow A.N fun t => bget Z[A.hi[t]!]! A.lo[t]!

/-- `W (c k) += P (T (RB (h k) + RA (l k)))` -/
def addW (P : ByteArray) (T RA RB l h c : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, W => W
  | k + 1, i, W =>
    let v := bget P T[RB[h[i]!]! + RA[l[i]!]!]!
    let q := c[i]!
    addW P T RA RB l h c k (i + 1) (W.modify q (· + v))

/-- `∑ W c * P (T (RB (h c) + RA (l c)))` -/
def dotW (P : ByteArray) (T RA RB l h W : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k + 1, i, a => dotW P T RA RB l h W k (i + 1) (a + W[i]! * bget P T[RB[h[i]!]! + RA[l[i]!]!]!)

@[inline] def rowA (A : Lt6) (m : UInt64) : Array Nat := let a := m &&& 0xffffffff
  Array.ofFn (n := A.D.size) fun i => posOf A.H (A.D[i.1]! &&& a)
@[inline] def rowB (A : Lt6) (m : UInt64) : Array Nat := let b := m >>> (32 : UInt64); let n := A.D.size
  Array.ofFn (n := n) fun i => posOf A.H (A.D[i.1]! &&& b) * n

/-- all blocks -/
def allW (d : Dat) (Tb : Array ByteArray) (rw : Array (Array Nat × Array Nat)) (xl xh : Array Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, W => W
  | k + 1, f, W =>
    let r := rw[d.gx[f]!]!
    let a := d.st[f]!
    allW d Tb rw xl xh k (f + 1) (addW Tb[d.kx[f]!]! d.A.T r.1 r.2 xl xh d.cid (d.st[f + 1]! - a) a W)

/-- the values of the inner sum at the representatives of group `q` -/
def grpV (d : Dat) (gn : Array Word) (Tb : Array ByteArray) (xl xh : Array Nat) (Cl Ch : Array (Array Nat)) (q : Nat) : Array Nat :=
  let A := d.A
  let mw := A.msk d.gw[q]!
  let rw := gn.map fun g => let m := permM g mw; (rowA A m, rowB A m)
  let W := (allW d Tb rw xl xh d.X.size 0 (Array.replicate d.C.size 0)).map (· % 243)
  d.gu[q]!.map fun u =>
    let f := d.fl[u]!
    let g := d.gx[f]!
    let m := permM gn[g]! (A.msk u)
    dotW Tb[d.kx[f]!]! A.T (rowA A m) (rowB A m) Cl[g]! Ch[g]! W d.C.size 0 0 % 243

structure Aux where
  gn : Array Word
  Tb : Array ByteArray
  xl : Array Nat
  xh : Array Nat
  Cl : Array (Array Nat)
  Ch : Array (Array Nat)
deriving Inhabited

def mkAux (d : Dat) (Gn : Array Word) (S : Array Nat) : Aux :=
  let A := d.A
  let gn := Gn
  let Y := d.X.map A.msk
  let im := fun t => permM gn[d.gx[d.fl[t]!]!]! (A.msk t)
  { gn := gn
    Tb := parr d.Rk.size fun k => tabA d Y S d.Rk[k]!
    xl := Array.ofFn (n := A.N) fun t => loP A (im t.1)
    xh := Array.ofFn (n := A.N) fun t => hiP A (im t.1)
    Cl := gn.map fun g => d.C.map fun c => loP A (permM g (A.msk c))
    Ch := gn.map fun g => d.C.map fun c => hiP A (permM g (A.msk c)) }

def mainV (d : Dat) (a : Aux) : Array (Array Nat) := parr d.gw.size (grpV d a.gn a.Tb a.xl a.xh a.Cl a.Ch)

/-- the number of maps modulo 243, if all checks pass -/
def rotTwo (s : Word) (Gc Gn : Array Word) (N : Nat) : Option Nat :=
  let d := mkDat s Gc Gn
  let S := mkStC d.A.D (posOf d.A.H)
  if wordsOk s Gc Gn && datOk N s Gc Gn d && stOkC true d.A.D S then
    let V := mainV d (mkAux d Gn S)
    some (sumTo N (fun t => V[d.gp[t]!]![d.gs[t]!]!) % 243)
  else none

end Dedekind.Fold
