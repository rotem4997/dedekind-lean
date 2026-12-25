"""choose a coordinate order for every representative; usage: orders.py prefix cap"""
import sys,json,time
from multiprocessing import Pool
from gen import *
pre,cap=sys.argv[1],int(sys.argv[2]); C=json.load(open(pre+'.json')); n=C['n']; els=[(tuple(a),d) for a,d in C['els']]
def cand(gs):
    ps=[els[g][0] for g in gs]; lab=list(range(n))
    ch=True
    while ch:
        ch=False
        for p in ps:
            for i in range(n):
                m=min(lab[i],lab[p[i]])
                if lab[i]!=m or lab[p[i]]!=m: lab[i]=lab[p[i]]=m;ch=True
    size=[lab.count(l) for l in lab]
    o1=sorted(range(n),key=lambda i:(size[i],lab[i],i)); o2=sorted(range(n),key=lambda i:(-size[i],lab[i],i))
    def pos(o): 
        t=[0]*n
        for k,i in enumerate(o): t[i]=k
        return tuple(t)
    return [pos(o1),pos(o2)]
def one(r):
    gs=C['reps'][r]; best=None; c0=cap
    for tau in cand(gs):
        gens=[(comp(comp(tau,els[g][0]),inv(tau)),els[g][1]) for g in gs]
        for high in (True,False):
            s=states(n,gens,c0,high)
            if s and (best is None or s[1]<best[1]): best=(s[0],s[1],tau,high,gens); c0=s[1]
    return best
if __name__=='__main__':
    t=time.time()
    with Pool(4) as P: B=P.map(one,range(len(C['reps'])),chunksize=1)
    print(pre,'time',round(time.time()-t,1),'unsolved',[r for r,b in enumerate(B) if b is None],'max',sorted([b[1] for b in B if b])[-8:],'sum',sum(b[1] for b in B if b))
    json.dump(B,open(pre+'_ord.json','w'))
