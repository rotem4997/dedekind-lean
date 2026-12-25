# interval classes of D_4 under S_4 and duality: prints (x, y, weight), in the index order of masks
import itertools,sys
n=int(sys.argv[1]);W=1<<n
D=[f for f in range(1<<W) if all(not(f>>u&1) or f>>(u|1<<b)&1 for u in range(W) for b in range(n))]
ix={f:i for i,f in enumerate(D)};N=len(D)
def im(f,p,dual):
    g=0
    for u in range(W):
        v=sum(1<<p[b] for b in range(n) if u>>b&1)
        if dual: bit=1-(f>>(W-1-u)&1)
        else: bit=f>>u&1
        g|=bit<<v
    return ix[g]
A=[[im(f,p,0) for f in D] for p in itertools.permutations(range(n))]
B=[[im(f,p,1) for f in D] for p in itertools.permutations(range(n))]
from collections import Counter
C=Counter()
size={}
for x in range(N):
    for y in range(N):
        if D[x]&~D[y]==0:
            C[min([(a[x],a[y]) for a in A]+[(b[y],b[x]) for b in B])]+=1
r=sorted(C.items())
def cost(x,y):
    I=[i for i in range(N) if D[x]&~D[i]==0 and D[i]&~D[y]==0]
    c=sum(D[p]&~D[q]==0 for p in I for q in I)
    return c*c*len(I)+2*len(I)**4
r=[(x,y,w,cost(x,y)) for (x,y),w in r]
import json;json.dump(r,open(f'reps{n}.json','w'))
print(len(r),sum(t[2] for t in r),sum(t[3] for t in r)/1e9,sorted((t[3]/1e9 for t in r),reverse=True)[:12])
