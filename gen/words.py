from gen import *
from five import powr
def W(p): return '['+','.join('(%d,%d)'%tuple(t) for t in word(p))+']'
def G(gs): return '['+','.join('(%s,false)'%W(g) for g in gs)+']'
tr=lambda i:cyc(10,[i,i+1])
D=cyc(10,[0,1,2,3,4],[5,6,7,8,9]); R=cyc(10,[0,1,2,3,4]); mu=cyc(10,[1,2,4,3],[6,7,9,8]); sw=cyc(10,*[[i,i+5] for i in range(5)])
path=[R]*4
for m in (mu,mu,mu,sw,mu,mu,mu): path+=[m]+[R]*4
Dg=[powr(D,k) for k in range(1,5)]
A=cyc(10,[4,5,6]);B=cyc(10,[7,8,9]); ab=[powr(A,1),powr(A,2),powr(B,1),powr(B,2)]
absy=[tr(0),tr(1),tr(2),cyc(10,[4,7],[5,8],[6,9]),cyc(10,[5,6]),cyc(10,[8,9])]
# <a, bc>: fixed 0, a on 1 2 3, bc on 4..9
A1=cyc(10,[1,2,3]);BC=cyc(10,[4,5,6],[7,8,9]);BR=cyc(10,[4,5,6]); a_bc=[powr(A1,1),powr(A1,2),powr(BC,1),powr(BC,2)]
bcsy=[cyc(10,[2,3]),BR,cyc(10,[4,7],[5,8],[6,9]),cyc(10,[5,6],[8,9]),powr(BR,2)]
