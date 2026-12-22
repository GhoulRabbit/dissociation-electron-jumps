"""Finite tests of the prefix and retie arguments with integer energies.

These examples use artificial interacting residuals. No electronic
Hamiltonian or asymptotic geometric estimate is inferred from them.
"""
from itertools import product

D = 120
G = 100 * D

def test(b, hosts, seed):
    # Chain indices are one-based. Each satellite follows its host.
    chain, sat, reference = [], [], []
    for i in range(1, b + 1):
        chain.append(len(reference))
        reference.append(1 - i % 2)
        if i in hosts:
            sat.append((len(reference) - 1, len(reference)))
            reference.append(0)
    m, k = len(reference), len(hosts)
    l, u = b // 2, b // 2 + k

    # Local lists can have different step sizes. Residual interactions
    # include products involving three or more sites and depend on settings.
    grid = []
    for i in range(m):
        step = 83 + (i * 7 + seed * 13) % 38
        grid.append(list(range(-3 * D, 4 * D, step)))
        assert grid[i][0] <= -2 * D and grid[i][-1] >= 2 * D
        assert 0 < step <= D

    def coupling(i, j, x, r):
        # At most h-1 terms of length h cross any cut.
        key = (seed * 31 + 5 * i + j)
        for a in range(i,j):
            key = (37 * key + 9 * x[a] + r[a]) % 103
        return key % 9 - 4

    assert sum((h - 1) * 4 for h in range(2, 7)) == D // 2

    def value(i, j, x, r):
        fields = sum(x[a] * grid[a][r[a]] + (r[a] + a) % 11
                     for a in range(i, j))
        return fields + sum(coupling(a, a + h, x, r) for h in range(2, 7)
                            for a in range(i, j - h + 1))

    r = []
    zero, one = (0,) * m, (1,) * m
    diff = 0
    for i in range(m):
        r.append(next(j for j, price in enumerate(grid[i]) if price >= -diff))
        assert abs(grid[i][r[i]] + diff) <= D
        diff = value(0, i+1, one, r) - value(0, i+1, zero, r)
        assert abs(diff) <= 2 * D

    # All phases. Include a simulated sector approximation of size D.
    base = value(0, m, zero, r)
    restricted = [None] * (m+1)
    for x in product((0,1), repeat=m):
        z = [i ^ a for i, a in zip(reference, x)]
        w = sum(a != b for a, b in zip(x, x[1:]))
        W = sum(x[a] != x[b] for a, b in zip(chain, chain[1:]))
        Q = sum(x[a] != x[b] for a, b in sat)
        n = sum(z)
        assert w <= W + 2 * Q and abs(n - l) <= k + W
        assert (W + Q == 0) == (x == zero or x == one)
        prefix = [value(0, i, x, r) for i in range(m+1)]
        for i in range(m+1):
            assert abs(prefix[-1] - prefix[i] - value(i,m,x,r)) <= D // 2
        assert abs(prefix[-1] - base) <= 3 * D * (1 + w)
        cost = G * (W + Q) + prefix[-1]
        if restricted[n] is None or restricted[n] > cost:
            restricted[n] = cost
    def F(j):
        lo = min(restricted[a] + G * (j - a) for a in range(min(j,m)+1))
        return lo + ((seed * 59 + j * j * 97) % (D+1))
    delta = F(u) - F(l)
    assert abs(delta) <= 13*D
    for j in range(4*m+1):
        gap = k * (F(j) - F(l)) - delta * (j - l)
        if j in (l,u):
            assert gap == 0
        else:
            assert 3*gap >= k*G
    return 2**m

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    tests = [(2,[2]), (4,[2,4]), (6,[2,4]), (8,[2,6]), (8,[2,4,6,8])]
    count = sum(test(b,hosts,seed) for b,hosts in tests for seed in (1,4,9))
    print(f'Prefix tuning and exact chord: {count} binary words in {3*len(tests)} systems.')
    print('All interval, occupation and excess-count checks passed.')
