"""Finite calculations for Sharp electron-number jumps. Python 3.9+, no packages."""
from fractions import Fraction as F
from math import isqrt
from itertools import combinations, product

def trial():
    a, b = F(1), F(1,4)
    s2 = 64*(a*b)**3/(a+b)**6
    energy = ((a*a+b*b)/2-a-b+a*b*(a*a+3*a*b+b*b)/(a+b)**3
              + s2*(a*b-a-b+5*(a+b)/16))/(1+s2)
    print('Hydride trial:',energy)
    assert energy < F(-1,2)

def seven():
    # Coordinates carry the offset along the third axis in units of sqrt(3).
    X = [(-1,0,0),(1,0,0),(F(-9,10),F(11,10),0),
         (F(-9,10),F(-11,20),F(11,20)),(F(-9,10),F(-11,20),F(-11,20)),
         (F(14,5),0,0),(F(21,5),0,0)]
    d = 10**12
    W = {}
    for i,j in combinations(range(7),2):
        b = F(sum(c*(a-b)**2 for c,a,b in zip([1,1,3],X[i],X[j])))
        l = isqrt(d*d*b.denominator//b.numerator)
        assert l*l*b <= d*d < (l+1)**2*b
        W[i+1,j+1] = F(l,d)
    def U(S):
        low=sum((W[e] for e in combinations(S,2)),F(0))-F(2,5)*(1 in S)
        return low,low+F(len(S)*(len(S)-1),2*d)
    A,B = (1,2,7),(3,4,5,6,7)
    lo,hi = (U(B)[0]-U(A)[1])/2,(U(B)[1]-U(A)[0])/2
    ref=U(A)[1]-lo*len(A)
    gaps=[U(S)[0]-hi*len(S)-ref for m in range(8)
          for S in combinations(range(1,8),m) if S not in (A,B)]
    assert len(gaps)==126 and min(gaps)>F(1,500)
    print('Eight protons: 126 competitors, certified gap > 1/500.')

    # Single adjustable site, Proposition 7.1. Distances are exact rationals
    # after squaring. The rotations are checked by distance multisets.
    C,F0=(1,3,6,7),(2,3,4,7)
    ring1=[(1,i,6,7) for i in (3,4,5)]
    ring2=[(2,i,j,7) for i,j in combinations((3,4,5),2)]
    def squares(S):
        return sorted(sum(c*(a-b)**2 for c,a,b in zip([1,1,3],X[i-1],X[j-1]))
                      for i,j in combinations(S,2))
    assert all(squares(S)==squares(C) for S in ring1)
    assert all(squares(S)==squares(F0) for S in ring2)
    def bare(S):
        return sum((W[e]*d for e in combinations(S,2)),F(0))
    a,b,c,f=map(bare,(A,B,C,F0))
    assert (a,b,c,f)==(1004807692307,3641081376624,2525843434785,2131680504343)
    rest=[S for m in range(8) for S in combinations(range(1,8),m)
          if S not in (A,B) and S not in ring1 and S not in ring2]
    assert len(rest)==120
    def loss(S,q):
        k=len(S)
        return 2*(bare(S)-q*(1 in S))+(k-5)*(a-q)+(3-k)*b
    for q in (382000000000,406000000000):
        lb=min(loss(S,q) for S in rest)
        assert lb>=17000000000 and lb-55>F('0.016')*d
    lower=(a+b-2*(f+6),a+3+b+10-2*f)
    upper=(2*c-a-3-b-10,2*(c+6)-a-b)
    best=(c-f-6,c+6-f)
    def inside(pair,u,v):
        return F(u)*d<pair[0]<=pair[1]<F(v)*d
    assert inside(lower,'0.3825280602','0.3825280603')
    assert inside(upper,'0.4057978006','0.4057978007')
    assert inside(best,'0.3941629304','0.3941629305')
    old=tuple(y-F(2,5)*d for y in upper)
    top=((upper[0]-lower[1])/2,(upper[1]-lower[0])/2)
    assert inside(old,'0.0057978006','0.0057978007')
    assert inside(top,'0.0116348701','0.0116348703')
    assert 2*old[1]<top[0]
    assert F('1.0036')**4*best[1]<F(2,5)*d<F('1.0037')**4*best[0]
    assert F(9,4)*top[0]/best[1]>F(33,500)
    assert F(26,5)*top[0]/d>F(3,50)
    print('Price interval: 120 strict competitors and two rotation classes of three.')
    print('Optimal price in (0.3941629304, 0.3941629305).')
    print('Optimized defect in (0.0116348701, 0.0116348703), more than twice the original.')

def windows():
    # Nonuniform rational spacings, one-based indices, ends truncated.
    x = [0]
    for i in range(1,10): x.append(x[-1]+1+F(i%3,10))
    n=len(x)-1
    def w(i,j):
        return 1/(x[j]-x[i]) if 1<=i<j<=n else F(0)
    a = {(i,j):w(i,j)-w(i-1,j)-w(i,j+1)+w(i-1,j+1)
         for i,j in combinations(range(1,n+1),2)}
    assert min(a.values())>0
    for s0 in product((-1,1),repeat=n):
        s=(0,)+s0
        actual=sum(w(i,j)*(s[i]*s[j]-(-1)**(i+j)) for i,j in a)
        delta=sum(v*(sum(s[i:j+1])**2-((j+1-i)%2))/2 for (i,j),v in a.items())
        assert delta==actual and delta>=0
    print('Irregular chain: 512 words.')

def corrections():
    for h in product(range(3),repeat=8):
        h=list(h)
        cap=0
        for l,r in ((0,3),(3,8)):
            t=0
            for i in range(l,r):
                t+=(-1)**(i+1)*h[i]
                cap=max(cap,abs(t))
            if t:
                j=next(i for i in range(l,r) if (-1)**(i+1)*t>0)
                h[j]-=abs(t)
        assert sum((-1)**(i+1)*v for i,v in enumerate(h))==0
        assert all(abs(sum((-1)**(i+1)*v for i,v in enumerate(h[:j])))<=2*cap
                   for j in range(9))
    print('Block corrections: 6561 inputs.')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions.')
    trial()
    seven()
    windows()
    corrections()
    print('All exact checks passed.')
