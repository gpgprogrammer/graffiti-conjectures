#!/usr/bin/env python3
"""Counterexample to Graffiti 'Written on the Wall' #222 (section 'Conjectures for graphs of girth >= 5'):
        size / independence  <=  n / average distance.
G_L = Hoffman–Singleton graph HS with a pendant path of L new vertices attached at one vertex.  Standard library only,
exact integer / rational arithmetic.  Usage: python3 verify.py [L]   (default L = 46)."""
from fractions import Fraction as F
import sys
L = int(sys.argv[1]) if len(sys.argv) > 1 else 46
# --- Hoffman–Singleton graph (Robertson's construction: pentagons P_h, pentagrams Q_i)
V = [('P', h, j) for h in range(5) for j in range(5)] + [('Q', i, j) for i in range(5) for j in range(5)]
idx = {v: k for k, v in enumerate(V)}; N = 50
adj = [set() for _ in range(N)]
def e(a, b): adj[idx[a]].add(idx[b]); adj[idx[b]].add(idx[a])
for h in range(5):
    for j in range(5):
        e(('P', h, j), ('P', h, (j + 1) % 5)); e(('Q', h, j), ('Q', h, (j + 2) % 5))
        for i in range(5): e(('P', h, j), ('Q', i, (h * i + j) % 5))
# (1) HS is srg(50,7,0,1): 7-regular, adjacent pairs have 0 common nbrs (no triangles), non-adjacent have 1 (no C4)
assert all(len(adj[v]) == 7 for v in range(N))
for u in range(N):
    for v in range(u + 1, N):
        c = len(adj[u] & adj[v]); assert c == (0 if v in adj[u] else 1)
# => A^2 + A - 6I = J, so the eigenvalues are 7 (once) and roots of x^2+x-6: 2 and -3. Hoffman: alpha(HS) <= 50*3/(7+3) = 15
alpha_HS_upper = F(50 * 3, 7 + 3); assert alpha_HS_upper == 15
# --- attach the path HS[0] - t1 - t2 - ... - tL
n = N + L
for k in range(L):
    adj.append(set()); a = 0 if k == 0 else N + k - 1; b = N + k
    adj[a].add(b); adj[b].add(a)
m = sum(len(s) for s in adj) // 2
# girth >= 5: HS has girth 5 (shown above), the tail is a pendant tree and creates no cycle.
# (2) alpha(G_L) = 15 + ceil(L/2): upper bound 15 (Hoffman, on HS) + ceil(L/2) (a path on L vertices);
#     lower bound: explicit independent set = a 15-set of HS avoiding vertex 0, plus t1, t3, t5, ...
def find_indep_HS_avoiding0():
    best = None
    def rec(cands, chosen):
        nonlocal best
        if best: return
        if len(chosen) == 15: best = list(chosen); return
        if len(chosen) + len(cands) < 15: return
        for i, v in enumerate(cands):
            rec([w for w in cands[i + 1:] if w not in adj[v]], chosen + [v])
            if best: return
    rec([v for v in range(1, N)], []); return best
I = find_indep_HS_avoiding0() + [N + k for k in range(0, L, 2)]
assert all(u not in adj[v] for u in I for v in I if u != v)
alpha = len(I); assert alpha == 15 + (L + 1) // 2
# (3) all distances by BFS, Wiener index W = sum over unordered pairs
W = 0
for s in range(n):
    d = [-1] * n; d[s] = 0; q = [s]
    for x in q:
        for y in adj[x]:
            if d[y] < 0: d[y] = d[x] + 1; q.append(y)
    assert min(d) >= 0
    W += sum(d)
W //= 2
lhs = F(m, alpha)
avg_pairs = F(W, n * (n - 1) // 2); rhs_pairs = F(n) / avg_pairs
avg_sq = F(2 * W, n * n);          rhs_sq = F(n) / avg_sq
print(f"L={L}: n={n}, size m={m}, alpha={alpha}, Wiener W={W}, girth=5")
print(f"  size/independence           = {lhs} = {float(lhs):.6f}")
print(f"  n/avgdist (pairs average)   = {rhs_pairs} = {float(rhs_pairs):.6f}  ->", "VIOLATED" if lhs > rhs_pairs else "holds")
print(f"  n/avgdist (n^2 average)     = {rhs_sq} = {float(rhs_sq):.6f}  ->", "VIOLATED" if lhs > rhs_sq else "holds")
assert m == 221 and alpha == 38 and W == 76726 and lhs > rhs_pairs and lhs > rhs_sq
print("ALL PASS: WoW 222 counterexample verified exactly (alpha = 38, m = 221, Wiener = 76726; violated under both averaging conventions)")
