"""Exact checks on raw double differences, including collisions. No network."""
from fractions import Fraction as Q
from itertools import combinations
from math import factorial
from functools import lru_cache
from random import Random
rng=Random(91771)

@lru_cache(None)
def poly(a):
    h=[Q(1)]
    for x in a:
        h=[v-x*u for u,v in zip(h+[0],[0]+h)]
    return h

@lru_cache(None)
def conv(a,b):
    n=len(a)
    assert n==len(b)
    p,q=poly(a),poly(b)
    return tuple(sum(p[i]*q[j]*Q(factorial(i)*factorial(j),factorial(k)*factorial(n))
                 for i in range(k,n+1) for j in (n+k-i,)) for k in range(n+1))
def ev(p,x):
    h=Q()
    for u in reversed(p): h=x*h+u
    return h
def dt(p,x):
    return ev([k*p[k] for k in range(1,len(p))],x)
def delete(a,i):
    return a[:i]+a[i+1:]
def two(a,i,k):
    return delete(delete(a,k),i)
def kernel(p,x,y):
    return (dt(p,x)*ev(p,y)-dt(p,y)*ev(p,x))/(y-x)
def mixed(a,b,x):
    return sum(t*ev(deleted_conv(a,b,i),x) for i,t in enumerate(a))
@lru_cache(None)
def deleted_conv(a,b,i):
    return tuple(sum(v)/len(b) for v in zip(*(conv(delete(a,i),delete(b,j)) for j in range(len(b)))))
def proofs(a,b,x,y):
    n=len(a);F=conv(a,b)
    edges=list(combinations(range(n),2))
    def data(x):
        H=[[ev(conv(delete(a,i),delete(b,j)),x) for j in range(n)] for i in range(n)]
        C=[[(x-a[i]-b[j])*H[i][j] for j in range(n)] for i in range(n)]
        W=[[(a[i]-b[j])*H[i][j] for j in range(n)] for i in range(n)]
        assert sum(map(sum,H))==n*dt(F,x)
        assert all(sum(row)==n*ev(F,x) for block in (C,zip(*C)) for row in block)
        return H,C,W
    H,C,W=data(x);K,_,_=data(y)
    rhs=Q()
    for i,k in edges:
        for j,l in edges:
            def D(Z): return Z[i][j]-Z[i][l]-Z[k][j]+Z[k][l]
            ap=two(a,i,k); bp=two(b,j,l)
            G=conv(ap,bp); r=(a[i]-a[k])*(b[j]-b[l])/(n-1)
            assert D(H)==r*dt(G,x)
            assert D(C)==-n*r*ev(G,x)
            assert D(W)==r*(mixed(ap,bp,x)-mixed(bp,ap,x))
            rhs+=r*r*kernel(G,x,y)
    assert n*n*kernel(F,x,y)-n*sum(u*v for row,col in zip(H,K) for u,v in zip(row,col))==rhs
    return len(edges)**2

count=0
for n in range(1,9):
    pairs=[(tuple(Q(rng.randrange(-8,9),rng.randint(1,7)) for i in range(n)),
            tuple(Q(rng.randrange(-8,9),rng.randint(1,7)) for i in range(n))),
           (tuple(Q(i%2) for i in range(n)),tuple(Q(i%3) for i in range(n))),
           (tuple(Q(0) for i in range(n)),tuple(Q(i-1) for i in range(n)))]
    for a,b in pairs:
        count+=proofs(a,b,Q(0),Q(3,7))+proofs(a,b,Q(3,7),Q(-5,9))
    print(f"degree {n} passed. Running total {count} ordered tests with i<k and j<l.",flush=True)
print("All raw cofactor, mixed and Bezout identities passed exactly.")
