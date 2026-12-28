import DedekindRot.Lat

/-!
# One 3-cycle (no Mathlib)

The sum `∑ u, ∑ x, A u (u ⊓ ¬x) * A x (x ⊓ ¬u)` over all monotone functions of six variables, where `A u y` counts
`e ≤ e' ≤ u`, `e ≤ z ≤ y`.  `u` runs over representatives of the classes under permutations of the variables, and `A x` is
stored for representatives only.  The representatives for `x` are split into parts, because all tables together do not fit into memory.
-/

namespace Dedekind.Fold

open Dedekind.Gram Dedekind.Grid

/-- the functions of five variables below the one with number `p`: numbers, masks, steps, and the places of the meets with `p` -/
structure Low where
  X : Array UInt64
  S : Array Nat
  S' : Array Nat
  R : Array Nat
deriving Inhabited

/-- the steps `s` between functions below `p`, in the new numbers `rk` -/
def lowSt (D : Array UInt64) (p : Nat) (rk s : Array Nat) : Array Nat :=
  let m := D[p]!
  (s.filter fun e => leB true D[packA e]! m && leB true D[packB e]! m).map fun e => rk[packA e]! * 8192 + rk[packB e]!

def mkLow (D : Array UInt64) (H S S' : Array Nat) (p : Nat) : Low :=
  let l := lst true D p
  let rk := (Array.range l.size).foldl (init := Array.replicate D.size 0) fun a i => a.set! l[i]! i
  ⟨l.map (D[·]!), lowSt D p rk S, lowSt D p rk S', Array.ofFn (n := D.size) fun a => rk[posOf H (D[a.1]! &&& D[p]!)]!⟩

def lowOk (D : Array UInt64) (S S' : Array Nat) (p : Nat) (L : Low) : Bool :=
  let l := lst true D p
  L.X == l.map (D[·]!) && L.S == lowSt D p L.R S && L.S' == lowSt D p L.R S' &&
  (List.range l.size).all (fun i => L.R[l[i]!]! == i) &&
  (List.range D.size).all fun a => decide (L.R[a]! < L.X.size) && L.X[L.R[a]!]! == D[a]! &&& D[p]! &&
    (!leB true D[a]! D[p]! || l[L.R[a]!]! == a)

structure One where
  A : Lt6
  /-- the steps for all functions of five variables, upwards and downwards -/
  S : Array Nat
  S' : Array Nat
  /-- the representatives; those with class `k` are the elements from `st k` to `st (k + 1)`; `gx` is the word to the representative -/
  Rk : Array Nat
  st : Array Nat
  gx : Array Nat
  /-- the number `p` belongs to entry `lw p` of `Lw` -/
  lw : Array Nat
  Lw : Array Low
  /-- the bounds of the parts -/
  bd : Array Nat
deriving Inhabited

def mkOneA (G : Array Word) (nP : Nat) (A0 : Lt6) (dn S S' : Array Nat) : One := Id.run do
  let N := A0.N
  let D := A0.D
  let n := D.size
  let pts := (Array.range 64).map UInt64.ofNat
  let inv := G.map fun g => G.findIdx fun h => pts.all fun x => permM h (permM g ((1 : UInt64) <<< x)) == (1 : UInt64) <<< x
  let mut cls := Array.replicate N N
  let mut K := 0
  let mut wd := Array.replicate N 0
  let mut reps := #[]
  for t in [0:N] do
    if cls[t]! == N then
      let m := A0.msk t
      let cost := fun u => dn[A0.lo[u]!]! * dn[A0.hi[u]!]!
      let mut b := t
      let mut bc := cost t
      for g in G do
        let u := A0.idx (permM g m)
        let c := cost u
        if c < bc then b := u; bc := c
      let mb := A0.msk b
      for g in [0:G.size] do
        let u := A0.idx (permM G[g]! mb)
        if cls[u]! == N then
          cls := cls.set! u K
          wd := wd.set! u inv[g]!
      reps := reps.push (mb, bc)
      K := K + 1
  let clsA := cls
  let A := mkLt K fun _ m => clsA[A0.idx m]!
  let mut st := Array.replicate (K + 1) 0
  for k in cls do st := st.modify (k + 1) (· + 1)
  for i in [0:K] do st := st.set! (i + 1) (st[i + 1]! + st[i]!)
  let wdA := wd
  let gx := Array.ofFn (n := N) fun t => wdA[A0.idx (A.msk t.1)]!
  let Rk := reps.map fun r => A.idx r.1
  let mut us := #[]
  let mut lw := Array.replicate n n
  for r in Rk do
    for p in [A.lo[r]!, A.hi[r]!] do
      if lw[p]! == n then
        lw := lw.set! p us.size
        us := us.push p
  let usA := us
  let Lw := parr us.size fun i => mkLow D A.H S S' usA[i]!
  let tot := reps.foldl (fun a r => a + r.2) 0
  let mut bd := #[0]
  let mut acc := 0
  for k in [0:K] do
    acc := acc + reps[k]!.2
    if acc * nP ≥ tot * bd.size && bd.size < nP then bd := bd.push (k + 1)
  while bd.size < nP + 1 do bd := bd.push K
  return ⟨A, S, S', Rk, st, gx, lw, Lw, bd⟩

def mkOne (G : Array Word) (nP : Nat) : One :=
  let A0 := mkLt 0 fun _ _ => 0
  let S := mkStC A0.D (posOf A0.H)
  mkOneA G nP A0 (parr A0.D.size fun p => (lst true A0.D p).size) S (revC S)

def oneOk (N : Nat) (G : Array Word) (nP : Nat) (d : One) : Bool :=
  let A := d.A; let D := A.D; let K := d.Rk.size
  G.all (fun g => wordOk 6 g && g.all fun t => decide (t.1 < t.2)) && A.ok N &&
  stOkC true D d.S && stOkC false D d.S' &&
  d.bd[0]! == 0 && d.bd[nP]! == K && (List.range nP).all (fun i => decide (d.bd[i]! ≤ d.bd[i + 1]!)) &&
  d.st[0]! == 0 && d.st[K]! == N &&
  (List.range K).all (fun k => decide (d.Rk[k]! < N) && decide (d.st[k]! ≤ d.st[k + 1]!) &&
    decide (d.lw[A.lo[d.Rk[k]!]!]! < d.Lw.size) && decide (d.lw[A.hi[d.Rk[k]!]!]! < d.Lw.size)) &&
  pall K (fun k => let r := d.Rk[k]!; (List.range (d.st[k + 1]! - d.st[k]!)).all fun i => let t := d.st[k]! + i
    decide (d.gx[t]! < G.size) && A.idx (permM G[d.gx[t]!]! (A.msk t)) == r) &&
  pall D.size fun p => d.lw[p]! ≥ d.Lw.size || lowOk D d.S d.S' p d.Lw[d.lw[p]!]!

/-! ### Tables -/

/-- zero outside the pairs `(i, j)` with `P i ⊆ Q j` -/
def mskC (P Q : Array UInt64) (G : Array ByteArray) : Array ByteArray :=
  Array.ofFn (n := Q.size) fun j => let g := G[j.1]!; let q := Q[j.1]!; crow P.size fun i => if leB true P[i]! q then bget g i else 0

/-- `A u y` for `u = (p, q)` and all `y = (i, j)` below, at place `j * |P| + i`, modulo 243 -/
def tabO (p q : Low) : ByteArray :=
  let P := p.X; let Q := q.X
  let np := P.size; let nq := Q.size
  let G := Array.ofFn (n := nq) fun j => let b := Q[j.1]!; crow np fun i => if leB true P[i]! b then 1 else 0
  let U := mskC P Q (zetaC nq np q.S' p.S' G)
  let Z := zetaC nq np q.S p.S (mskC P Q (zetaC nq np q.S p.S U))
  crow (nq * np) fun e => bget Z[e / np]! (e % np)

@[inline] def One.p (d : One) (k : Nat) : Low := d.Lw[d.lw[d.A.lo[d.Rk[k]!]!]!]!
@[inline] def One.q (d : One) (k : Nat) : Low := d.Lw[d.lw[d.A.hi[d.Rk[k]!]!]!]!

/-- `∑ t, P (…) * Q (…)` over one class -/
def oneL (P Q : ByteArray) (np : Nat) (Rl Rh lx hx : Array Nat) (nq : Nat) (Ql Qh ag bg gx : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | k + 1, t, a =>
    let g := gx[t]!
    oneL P Q np Rl Rh lx hx nq Ql Qh ag bg gx k (t + 1)
      (a + bget P (Rh[hx[t]!]! * np + Rl[lx[t]!]!) * bget Q (Qh[bg[g]!]! * nq + Ql[ag[g]!]!))

/-- all classes from `k` on -/
def oneB (d : One) (Tb : Array ByteArray) (k0 : Nat) (P : ByteArray) (np : Nat) (Rl Rh lx hx ag bg : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | m + 1, k, a =>
    let pk := d.p k
    let s := d.st[k]!
    oneB d Tb k0 P np Rl Rh lx hx ag bg m (k + 1)
      (oneL P Tb[k - k0]! np Rl Rh lx hx pk.X.size pk.R (d.q k).R ag bg d.gx (d.st[k + 1]! - s) s a)

/-- the part `x` in the classes from `k0` to `k0 + m`, for the representative `r` as `u` -/
def oneV (d : One) (G : Array Word) (Tb : Array ByteArray) (lx hx : Array Nat) (k0 m r : Nat) : Nat :=
  let A := d.A
  let w := dualM (A.msk d.Rk[r]!)
  let ag := G.map fun g => loP A (permM g w)
  let bg := G.map fun g => hiP A (permM g w)
  let p := d.p r; let q := d.q r
  oneB d Tb k0 (tabO p q) p.X.size p.R q.R lx hx ag bg m k0 0

/-- part `i` of `nP` of the number of maps, modulo 243 -/
def rotOne (G : Array Word) (N nP i : Nat) : Option Nat :=
  let d := mkOne G nP
  if oneOk N G nP d then
    let k0 := d.bd[i]!
    let m := d.bd[i + 1]! - k0
    let Tb := parr m fun k => tabO (d.p (k0 + k)) (d.q (k0 + k))
    let lx := Array.ofFn (n := N) fun t => loP d.A (dualM (d.A.msk t.1))
    let hx := Array.ofFn (n := N) fun t => hiP d.A (dualM (d.A.msk t.1))
    some (psum d.Rk.size (fun r => (d.st[r + 1]! - d.st[r]!) * (oneV d G Tb lx hx k0 m r % 243)) % 243)
  else none

end Dedekind.Fold
