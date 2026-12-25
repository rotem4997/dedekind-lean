"""Untrusted certificate generator for Dedekind.Cert.  usage: gen.py n p k dual out_prefix [maxstates]
Writes prefix.json: group elements as words, subgroups of index < p^k, weights, representatives."""
import sys, json, itertools, time
sys.setrecursionlimit(10**6)
def comp(p,q): return tuple(p[i] for i in q)            # p after q
def inv(p):
    r=[0]*len(p)
    for i,j in enumerate(p): r[j]=i
    return tuple(r)
def cyc(n,*cs):
    p=list(range(n))
    for c in cs:
        for a,b in zip(c,c[1:]+c[:1]): p[a]=b
    return tuple(p)
def sylow(n,p):
    g=[];a=0;m=n;blocks=[];q=1
    while q*p<=n:q*=p
    while q>1:
        while m>=q: blocks.append((a,q));a+=q;m-=q
        q//=p
    for a,q in blocks:
        s=p
        while s<=q:
            h=s//p; g.append(cyc(n,*[[a+t+h*j for j in range(p)] for t in range(h)])); s*=p
    return g
def word(p):
    """word (first letter applied last) with wIdx(word)=p : p = t1 t2 ... tk as a product"""
    p=list(p);w=[]
    for i in range(len(p)):
        while p[i]!=i:
            j=p[i]                       # left-multiply by (i j)
            w.append([i,j]); p=[j if x==i else i if x==j else x for x in p]
    return w
def wIdx(w,j):
    for a,b in reversed(w): j=b if j==a else a if j==b else j
    return j
class Grp:
    def __init__(s,n,gens):
        s.n=n; e=(tuple(range(n)),0); s.el=[e]; s.ix={e:0}
        for x in s.el:
            for g in gens:
                y=(comp(x[0],g[0]),x[1]^g[1])
                if y not in s.ix: s.ix[y]=len(s.el); s.el.append(y)
        s.N=len(s.el)
        s.T=[[s.ix[(comp(a[0],b[0]),a[1]^b[1])] for b in s.el] for a in s.el]
        s.inv=[r.index(0) for r in s.T]
    def close(s,S):
        H=[0];seen={0}
        for x in H:
            for g in S:
                y=s.T[x][g]
                if y not in seen: seen.add(y);H.append(y)
        return frozenset(seen)
    def frattini(s,L,p):
        S=set()
        for g in L:
            x=g
            for _ in range(p-1): x=s.T[x][g]
            S.add(x)
        if p>2:
            for a in L:
                for b in L: S.add(s.T[s.T[a][b]][s.T[s.inv[a]][s.inv[b]]])
        return s.close(S-{0})
    def maximal(s,L,p):
        Phi=s.frattini(L,p); basis=[];cur=Phi
        for g in sorted(L):
            if g not in cur: basis.append(g);cur=s.close(set(cur)|{g})
        r=len(basis); co={}
        for v in itertools.product(range(p),repeat=r):
            c=0
            for t in range(r):
                for _ in range(v[t]): c=s.T[c][basis[t]]
            for f in Phi: co[s.T[c][f]]=v
        out=[]
        for a in itertools.product(range(p),repeat=r):
            nz=[x for x in a if x]
            if nz and nz[0]==1: out.append(frozenset(g for g in L if sum(x*y for x,y in zip(a,co[g]))%p==0))
        return basis,out
def act(p,x): return sum(1<<p[i] for i in range(len(p)) if x>>i&1)
def zero(G,K):
    """twisted element and point with x_{sigma j} != x_j for all j"""
    n=G.n
    for g in sorted(K):
        p,d=G.el[g]
        if not d: continue
        col=[None]*n; ok=True
        for i in range(n):
            if col[i] is None:
                j=i;c=0
                while col[j] is None: col[j]=c;c^=1;j=p[j]
                if c!=0: ok=False;break
        if ok: return g,sum(c<<i for i,c in enumerate(col))
    return None
def states(n,gens,cap,high=True):
    """phi and memo size of the pivot rule used in Lean; None if more than cap states"""
    W=1<<n; lab=[-1]*W;reps=[]; tabs=[[act(p,x)^((W-1) if d else 0) for x in range(W)] for p,d in gens]
    # K0-orbits: words of even duality; do a signed union: orbits of the literals
    # literal (x,a) -> (gx, a^d)
    lab={}; m=0; R=[]
    for x in range(W):
        for a in (1,0):
            if (x,a) in lab: continue
            st=[(x,a)];lab[(x,a)]=m;R.append((x,a));m+=1
            while st:
                y,b=st.pop()
                for t,(p,d) in zip(tabs,gens):
                    z=(t[y],b^d)
                    if z not in lab: lab[z]=m-1;st.append(z)
    var={};vs=[]
    for x in range(W):
        l1,l0=lab[(x,1)],lab[(x,0)]
        if l1==l0: return 0,0
        if l1 not in var and l0 not in var: var[l1]=len(vs);var[l0]=len(vs);vs.append((l1,l0,x))
    # forced masks
    import functools
    succ=[set() for _ in range(m)]
    for x in range(W):
        for b in range(n):
            if not x>>b&1:
                y=x|1<<b
                succ[lab[(x,1)]].add(lab[(y,1)]); succ[lab[(y,0)]].add(lab[(x,0)])
    reach=[None]*m
    def go(l):
        if reach[l] is None:
            r=1<<l
            for k in succ[l]:
                if k!=l: r|=go(k)
            reach[l]=r
        return reach[l]
    for l in range(m): go(l)
    hi=[max(0,0)]*len(vs); 
    top={}
    for x in range(W): top[var[lab[(x,1)]]]=x
    order=sorted(range(len(vs)),key=lambda v:top[v]) if high else list(range(len(vs)))
    pos={v:i for i,v in enumerate(order)}
    def vm(r):
        s=0
        while r:
            b=r&-r; s|=1<<pos[var[b.bit_length()-1]]; r^=b
        return s
    f=[None]*len(vs)
    for v,(l1,l0,x) in enumerate(vs):
        r1,r0=reach[l1],reach[l0]
        f[pos[v]]=(None if r1>>l0&1 else vm(r1), None if r0>>l1&1 else vm(r0))
    memo={0:1}
    class Big(Exception): pass
    def rec(S):
        r=memo.get(S)
        if r is None:
            if len(memo)>cap: raise Big
            i=S.bit_length()-1 if high else (S&-S).bit_length()-1; a,b=f[i]
            r=(0 if a is None else rec(S&~a))+(0 if b is None else rec(S&~b)); memo[S]=r
        return r
    try: return rec((1<<len(vs))-1),len(memo)
    except Big: return None
def main():
    n,p,k,dual=map(int,sys.argv[1:5]); out=sys.argv[5]; q=p**k
    gens=[(g,0) for g in sylow(n,p)]+([(tuple(range(n)),1)] if dual else [])
    G=Grp(n,gens); N=G.N; t=time.time()
    fam={frozenset(range(N)):None}; level=list(fam)
    for j in range(k):
        nxt=[]
        for L in level:
            b,mx=G.maximal(L,p); fam[L]=b
            if j<k-1:
                for M in mx:
                    if M not in fam: fam[M]=None;nxt.append(M)
        level=nxt
    fl=sorted(fam,key=lambda K:(len(K),sorted(K)))
    # the family contains the Frattini-minimal generators; weights by truncated inversion
    mask={K:sum(1<<i for i in K) for K in fl}; wt={}
    for K in fl:
        wt[K]=1-sum(wt[J] for J in fl if len(J)<len(K) and mask[J]&mask[K]==mask[J])
    reps=[]; info={}; ents=[]
    for K in fl:
        E=dict(mask=mask[K],gens=fam[K],wt=wt[K],rep=None,conj=[],wit=[0,0]); ents.append(E)
        if wt[K]%q==0: continue
        z=zero(G,K)
        if z: E['wit']=list(z); continue
        if K in info:
            r,g=info[K]                       # K = g K_r g^-1
            Kr,gensr=reps[r]
            gg=[G.T[G.T[g][h]][G.inv[g]] for h in gensr]
            E.update(gens=gg,rep=r,conjel=g); continue
        r=len(reps); reps.append((K,fam[K]))
        for g in range(N):
            C=frozenset(G.T[G.T[g][h]][G.inv[g]] for h in K)
            if C not in info: info[C]=(r,g)
        E.update(rep=r,conjel=0)
    print('N',N,'subgroups',len(fl),'nonzero weight',sum(w%q!=0 for w in wt.values()),'reps',len(reps),round(time.time()-t,1),flush=True)
    json.dump(dict(n=n,p=p,k=k,els=[[list(a),d] for a,d in G.el],entries=ents,reps=[r[1] for r in reps]),open(out+'.json','w'))
if __name__=='__main__': main()
