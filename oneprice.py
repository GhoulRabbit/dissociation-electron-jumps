"""A finite rational exclusion for a Coulomb comparison on six points.

Input boxes contain the red-red distance R and the four distances r_i
from the distinguished red point to the blue points, in decreasing order.
All tests allow equality. Only strict violations discard a box.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import Counter

I = (1,2,3,4)
pairs = tuple(combinations(I,2))

def test(a,b):
    # Narrow using R >= r1 >= r2 >= r3 >= r4.
    for j in (3,2,1,0):
        a[j] = max(a[j],a[j+1])
    for j in I:
        b[j] = min(b[j],b[j-1])
    if any(v>t for v,t in zip(a,b)):
        return "order"
    # s_i is the distance to the other red point.
    S = [b[0]+u for u in b]
    for i in I:
        if a[i]>1:
            S[i] = min(S[i],a[i]/(a[i]-1))
        if a[0]>b[i]+S[i]:
            return "triangle"
    # Lower bounds for the six blue inverse distances.
    w = {}
    rows = [F(0)]*5
    for i,j in pairs:
        u = 1/min(b[i]+b[j],S[i]+S[j])
        if a[i] and a[j]:
            u = max(u,1+1/b[0]-1/a[i]-1/a[j])
        rows[i] += u
        rows[j] += u
        if rows[i]>1 or rows[j]>1:
            return "row"
        w[i,j] = u
    # Projection on the red axis (increasing in R when R >= r_i).
    d = {i:max(-b[i],(a[0]**2+a[i]**2-S[i]**2)/(2*a[0])) for i in I}
    for J in (I,I[1:]):
        # Double counting gives the budget on the sum inside J.
        budget = (F(len(J))-sum(w[i,j] for i,j in pairs if (i in J)!=(j in J)))/2
        # All arithmetic in this file is rational, including the empty sum above.
        cap = len(J)*sum(b[i]**2 for i in J)-max(0,sum(d[i] for i in J))**2
        active = sorted(w[i,j] for i,j in combinations(J,2))
        assert budget >= sum(active)
        # Minimize the sum of squared distances subject to the lower bounds
        # on inverse distances. Fix any lower bound above the current mean.
        while active and len(active)*active[-1]>budget:
            u = active.pop()
            budget -= u
            cap -= 1/(u*u)
        if not active:
            assert budget==0
            if cap<0:
                return "spread"+str(len(J))
        elif cap*budget**2<len(active)**3:
            return "spread"+str(len(J))
    return None

def run():
    todo=[([F(183,100),F(183,100),F(0),F(0),F(0)],[F(10)]*5,0)]
    stats=Counter()
    height=0
    nodes=0
    while todo:
        a,b,k=todo.pop()
        nodes+=1
        height=max(height,k)
        fail=test(a,b)
        if fail:
            stats[fail]+=1
            continue
        if k>=60:
            raise AssertionError((a,b))
        j=max(range(5),key=lambda i:(b[i]-a[i])/(1+a[i]))
        midpoint=(a[j]+b[j])/2
        assert a[j]<midpoint<b[j]
        u,v=a[:],b[:]
        u[j]=v[j]=midpoint
        todo.extend([(u,b,k+1),(a,v,k+1)])
    assert nodes==2*sum(stats.values())-1
    print("Single price: %d terminal boxes, depth %d."%(sum(stats.values()),height))
    print("Discards:", sorted(stats.items()))
    print("Rational exclusion passed.")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions.")
    run()
