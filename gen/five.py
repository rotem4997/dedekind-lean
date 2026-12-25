import json,sys
from gen import *
def w(p): return '['+','.join('(%d,%d)'%tuple(t) for t in word(p))+']'
def powr(p,k):
    r=tuple(range(len(p)))
    for _ in range(k): r=comp(p,r)
    return r
if __name__=='__main__':
    a=cyc(10,[5,6,7,8,9]); mu=cyc(10,[6,7,9,8])
    print('gens5','['+','.join('(%s,false)'%w(powr(a,k)) for k in range(1,5))+']')
    print('sym5','['+','.join(['[(%d,%d)]'%(i,i+1) for i in range(4)]+[w(mu)])+']')
    s=cyc(10,[3,4,5,6,7,8,9]); mu=cyc(10,[4,6,5,9,7,8]) # x->3x on Z/7 shifted by 3
    mu=tuple([0,1,2]+[3+(3*x)%7 for x in range(7)])
    print('gens7','['+','.join('(%s,false)'%w(powr(s,k)) for k in range(1,7))+']')
    print('sym7','['+','.join(['[(0,1)]','[(1,2)]',w(mu)])+']')
