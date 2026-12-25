import json
from gen import *
from words import ab,absy,a_bc,bcsy
C=json.load(open('c10_27.json'));B=json.load(open('c10_27_ord.json'));els=[(tuple(a),d) for a,d in C['els']];ix={e:i for i,e in enumerate(els)}
def tau(m):
    t=[None]*10
    for a,b in m.items(): t[a]=b
    return tuple(t)
T={0:(tau({0:4,1:5,2:6,3:7,4:8,5:9,6:0,7:1,8:2,9:3}),ab,absy,25861677069383652640,0),
   1:(tau({0:1,1:2,2:3,3:4,4:5,5:6,6:7,7:8,8:9,9:0}),a_bc,bcsy,506885470393492,1),
   2:(tau({0:1,1:2,2:3,3:4,5:5,4:6,6:7,7:8,8:9,9:0}),a_bc,bcsy,506885470393492,1)}
for r,(t,g,sy,v,same) in T.items():
    ids=[ix[(comp(comp(inv(t),h),t),0)] for h in g]
    C['reps'][r]=ids
    B[r]=[v,5000000,t,True,[[h,0] for h in g],[list(s) for s in sy],same]
    for e in C['entries']:
        if e['rep']==r:
            c=els[e['conjel']][0]; e['gens']=[ix[(comp(comp(c,els[i][0]),inv(c)),0)] for i in ids]
json.dump(C,open('c10_27s.json','w'));json.dump(B,open('c10_27s_ord.json','w'))
