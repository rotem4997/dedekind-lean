"""certificates for small groups given by hand: M10 mod 7 (C7) and mod 25 (C5 x C5)"""
import sys
from gen import *
from five import powr
def W(p): return '['+','.join('(%d,%d)'%tuple(t) for t in word(p))+']'
n=10
def emit(Name,p,k,gens,reps,rho,sy,vals,piv,extra=''):
    """reps: list of (generator permutations, value, sym words)"""
    G=Grp(n,[(g,0) for g in gens]); N=G.N; q=p**k; e=0
    while p**e<N: e+=1
    fam=[frozenset(range(N))]
    if k==2: fam+=G.maximal(fam[0],p)[1]
    fam.sort(key=lambda K:len(K)); ents=[];tot=0
    masks=[sum(1<<i for i in K) for K in fam]; wts=[]
    for i,K in enumerate(fam):
        wts.append(1-sum(wts[j] for j in range(i) if masks[j]&masks[i]==masks[j]))
        # find rep and conjugator
        ok=False
        for r,(gs,v,_) in enumerate(reps):
            for c in conjs:
                im=[comp(comp(c,g),inv(c)) for g in gs]
                if all((x,0) in G.ix for x in im):
                    ii=[G.ix[(x,0)] for x in im]
                    if G.close(ii)==K: ok=True;break
            if ok: break
        assert ok,i
        tot+=wts[i]*v
        ents.append('⟨%d,%s,%d,some %d,%s,(0,0)⟩'%(masks[i],ii,wts[i],r,W(c)))
    assert (tot-rho)%q==0,(tot%q); print(Name,tot,tot%q,wts)
    D='../Dedekind/Data/'
    with open(D+Name+'.lean','w') as f:
        f.write(f'import Dedekind.Sylow\nimport Dedekind.Sym\n{extra}\n/-! Generated file. -/\n\nnamespace Dedekind.{Name}\n\n')
        f.write('def words : Array (Word × Bool) := #[\n  '+',\n  '.join('(%s,false)'%W(a) for a,d in G.el)+']\n\n')
        f.write(f'def cert : Cert := ⟨{n}, {p}, {k}, {e}, words, #[\n  '+',\n  '.join(ents)+']⟩\n\n')
        for r,(gs,v,s) in enumerate(reps):
            if isinstance(s,str): f.write(s); continue
            f.write(f'def r{r} : Gens × ℕ := (['+', '.join('(%s,false)'%W(g) for g in gs)+f'], {v})\n')
            f.write(f'theorem r{r}_ok : Nat.card {{f : D {n} // ∀ g ∈ r{r}.1, gEl {n} g • f = f}} = r{r}.2 :=\n  card_fixed_sym (sy := ['+','.join(W(x) for x in s)+f']) (path := false) (piv := {piv}) (by native_decide)\n\n')
        L=', '.join(f'r{r}' for r in range(len(reps)))
        f.write(f'def reps : Reps := #[{L}]\n\ntheorem reps_ok : ∀ r ∈ reps.toList, Nat.card {{f : D {n} // ∀ g ∈ r.1, gEl {n} g • f = f}} = r.2 := by\n  show ∀ r ∈ [{L}], _\n  exact '+''.join(f'List.forall_mem_cons.2 ⟨r{r}_ok, ' for r in range(len(reps)))+'(fun _ h => absurd h List.not_mem_nil)'+'⟩'*len(reps)+'\n\n')
        f.write(f'instance : Fact (Nat.Prime cert.p) := ⟨show Nat.Prime {p} by norm_num⟩\n\ntheorem check_ok : cert.check reps {rho} = true := by native_decide\n\n')
        f.write(f'theorem main : (M {n} : ℤ) ≡ {rho} [ZMOD {q}] := by\n  have h := Cert.sound cert reps {rho} check_ok reps_ok\n  have e : ((cert.p : ℤ) ^ cert.k) = {q} := by show ((({p} : ℕ) : ℤ) ^ {k}) = {q}; norm_num\n  rw [e] at h\n  exact h\n\nend Dedekind.{Name}\n')
if __name__=='__main__':
    s=cyc(10,[3,4,5,6,7,8,9]); mu=tuple([0,1,2]+[3+(3*x)%7 for x in range(7)])
    conjs=[tuple(range(10))]
    tr=lambda i:cyc(10,[i,i+1])
    emit('M10mod7',7,1,[s],[([powr(s,k) for k in range(1,7)],1043977055227,[tr(0),tr(1),mu])],1043977055227%7,None,None,'pivHigh')
