"""emit Lean files from prefix.json + prefix_ord.json; usage: emit.py prefix Name rho chunks"""
import sys,json,os
from gen import *
pre,Name,rho,ch=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
C=json.load(open(pre+'.json'));B=json.load(open(pre+'_ord.json')); n,p,k=C['n'],C['p'],C['k']; els=[(tuple(a),d) for a,d in C['els']]
b=lambda x:'true' if x else 'false'
W=lambda w:'['+','.join('(%d,%d)'%tuple(t) for t in w)+']'
D='../Dedekind/Data/'; os.makedirs(D,exist_ok=True)
e=0
while p**e<len(els): e+=1
# element words are products t1 t2 ... tk as permutations
for (q,d) in els: 
    w=word(q); assert all(wIdx(w,j)==q[j] for j in range(n))
total=0
E=[]
for x in C['entries']:
    r=x['rep']; c=[]
    if r is not None:
        c=comp(els[x['conjel']][0],inv(tuple(B[r][2])))
        for h,g in zip(B[r][4],x['gens']): assert comp(c,tuple(h[0]))==comp(els[g][0],c) and h[1]==els[g][1]
        total+=x['wt']*B[r][0]; c=word(c)
    E.append('⟨%d,%s,%d,%s,%s,(%d,%d)⟩'%(x['mask'],x['gens'],x['wt'],'none' if r is None else 'some %d'%r,W(c),*x['wit']))
q=p**k; assert (total-rho)%q==0,(total%q)
print(Name,'sum',total,'mod',q,'=',total%q,'reps',len(B))
used=[]
order=sorted(range(len(B)),key=lambda r:-B[r][1]); bins=[[] for _ in range(ch)]; load=[0]*ch
same={r:(B[r][6] if len(B[r])>6 else r) for r in range(len(B))}
for r in order:
    if same[r]!=r: continue
    i=load.index(min(load)); bins[i].append(r); load[i]+=B[r][1]+20000
for i,bn in enumerate(bins):
    with open(D+f'{Name}Count{i}.lean','w') as f:
        f.write(f'import Dedekind.Sym\n\n/-! Generated file. Certified fixed-point counts. -/\n\nnamespace Dedekind.{Name}\n\n')
        for r in sorted(bn):
            v,st,tau,high,gens=B[r][:5]; sy=B[r][5] if len(B[r])>5 else None
            g='['+', '.join('(%s,%s)'%(W(word(a)),b(d)) for a,d in gens)+']'
            f.write(f'def r{r} : Gens × ℕ := ({g}, {v})\n')
            f.write(f'theorem r{r}_ok : Nat.card {{f : D {n} // ∀ g ∈ r{r}.1, gEl {n} g • f = f}} = r{r}.2 :=\n  '+('card_fixed ' if sy is None else 'card_fixed_sym (sy := ['+', '.join(W(word(tuple(x))) for x in sy)+']) (path := false) ')+f'(piv := {"pivHigh" if high else "pivLow"}) (by native_decide)\n\n')
        f.write(f'end Dedekind.{Name}\n')
with open(D+f'{Name}Cert.lean','w') as f:
    f.write(f'import DedekindCompute\n\n/-! Generated file. Certificate for `M {n}` modulo `{p}^{k}`. -/\n\nnamespace Dedekind.{Name}\n\nset_option maxRecDepth 100000\n\n')
    f.write(f'def words : Array (Word × Bool) := #[\n  '+',\n  '.join('(%s,%s)'%(W(word(a)),b(d)) for a,d in els)+']\n\n')
    parts=[E[i:i+50] for i in range(0,len(E),50)]
    for i,P in enumerate(parts): f.write(f'def e{i} : Array Entry := #[\n  '+',\n  '.join(P)+']\n\n')
    f.write(f'def cert : Cert := ⟨{n}, {p}, {k}, {e}, words, #['+', '.join(f'e{i}' for i in range(len(parts)))+f'].flatten⟩\n\nend Dedekind.{Name}\n')
with open(D+f'{Name}.lean','w') as f:
    f.write(f'import Dedekind.Sylow\nimport Dedekind.Data.{Name}Cert\n'+''.join(f'import Dedekind.Data.{Name}Count{i}\n' for i in range(ch))+f'\n/-! Generated file. -/\n\nnamespace Dedekind.{Name}\n\nset_option maxRecDepth 100000\n\n')
    f.write('def reps : Reps := #['+', '.join(f'r{same[r]}' for r in range(len(B)))+']\n\n')
    t='(fun _ h => absurd h List.not_mem_nil)'
    f.write('theorem reps_ok : ∀ r ∈ reps.toList, Nat.card {f : D %d // ∀ g ∈ r.1, gEl %d g • f = f} = r.2 := by\n'%(n,n))
    f.write('  show ∀ r ∈ ['+', '.join(f'r{same[r]}' for r in range(len(B)))+'], _\n')
    f.write('  exact '+''.join(f'List.forall_mem_cons.2 ⟨r{same[r]}_ok, ' for r in range(len(B)))+t+'⟩'*len(B)+'\n\n')
    f.write(f'instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime {p} by norm_num⟩\n\n')
    f.write(f'theorem check_ok : cert.check reps {rho} = true := by native_decide\n\n')
    f.write(f'theorem main : (M {n} : ℤ) ≡ {rho} [ZMOD {q}] := by\n  have h := Cert.sound cert reps {rho} check_ok reps_ok\n  have e : ((cert.p : ℤ) ^ cert.k) = {q} := by show ((({p} : ℕ) : ℤ) ^ {k}) = {q}; norm_num\n  rw [e] at h\n  exact h\n\nend Dedekind.{Name}\n')
