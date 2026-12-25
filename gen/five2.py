import emitsmall as E
from gen import *
from words import D,Dg,path,W,tr
from five import powr
import itertools
a=cyc(10,[5,6,7,8,9]); mu=cyc(10,[6,7,9,8]); b=cyc(10,[0,1,2,3,4])
sw=cyc(10,*[[i,i+5] for i in range(5)])
ide=tuple(range(10)); pw=[]
for m in range(4): # multiplier 2^m on the first block
    pw.append(tuple([(pow(2,m)*x)%5 for x in range(5)]+[5,6,7,8,9]))
E.conjs=[comp(s,m) for s in (ide,sw) for m in pw]
full='def r2 : Gens × ℕ := ([%s], 71716)\n'%', '.join('(%s,false)'%W(g) for g in (a,b))+'theorem r2_ok : Nat.card {f : D 10 // ∀ g ∈ r2.1, gEl 10 g • f = f} = r2.2 :=\n  card_fixed (piv := pivHigh) (by native_decide)\n\n'
E.emit('M10mod25',5,2,[a,b],[([powr(a,k) for k in range(1,5)],16578128790019768076,[tr(i) for i in range(4)]+[mu]),(Dg,21112046608495136,'def r1 : Gens × ℕ := diag\ntheorem r1_ok : Nat.card {f : D 10 // ∀ g ∈ r1.1, gEl 10 g • f = f} = r1.2 := diag_ok\n\n'),([a,b],71716,full)],16,None,None,'pivHigh','import Dedekind.Data.M10Diag')
open('../Dedekind/Data/M10Diag.lean','w').write('import Dedekind.Sym\n\n/-! Generated file. Functions fixed by `(0 1 2 3 4)(5 6 7 8 9)`. -/\n\nnamespace Dedekind\n\ndef diag : Gens × ℕ := (['+', '.join('(%s,false)'%W(g) for g in Dg)+'], 21112046608495136)\n\ntheorem diag_ok : Nat.card {f : D 10 // ∀ g ∈ diag.1, gEl 10 g • f = f} = diag.2 :=\n  card_fixed_sym (path := true) (sy := ['+', '.join(map(W,path))+']) (piv := pivHigh) (by native_decide)\n\nend Dedekind\n')
