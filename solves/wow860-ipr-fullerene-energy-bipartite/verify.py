#!/usr/bin/env python3
"""Graffiti WoW #860: for every IP-isomer (IPR fullerene) G, sum of positive adjacency eigenvalues <= b(G) - 1,
b(G) = order of a largest induced bipartite subgraph.
Proof structure (see POST.md):
  (a) b(G) >= n - floor(sqrt(12n/5))  [Faria–Klein–Stehlik: delete <= sqrt(12n/5) edges -> bipartite; delete one endpoint each]
  (b) sum_pos = E(G)/2 <= sqrt(2mn)/2 = (sqrt(3)/2) n   [McClelland, m = 3n/2]
  (c) for n >= 142: (sqrt3/2) n <= n - floor(sqrt(12n/5)) - 1  -- checked here EXACTLY with integer arithmetic
  (d) for 60 <= n <= 140: every IPR isomer has sum_pos <= n - floor(sqrt(12n/5)) - 1 -- see sweep_ipr.py logs (float, margin >= 0.41)
This script verifies (c) exactly for 150 <= n <= 10^7 and monotonicity beyond, and re-checks C60 and C70 exactly-ish."""
from math import isqrt
from fractions import Fraction as F
def ok(n):
    # need (sqrt3/2) n <= n - s - 1 with s = floor(sqrt(12n/5)); i.e. 3 n^2 / 4 <= (n - s - 1)^2 with n-s-1 >= 0
    s=isqrt(12*n//5); r=n-s-1
    return r>=0 and 3*n*n <= 4*r*r
assert not ok(141) and all(ok(n) for n in range(142,150))
bad=[n for n in range(142,10**7) if not ok(n)]
print("(c) holds for every n in [142, 10^7):", not bad)
# beyond 10^7: r/n >= 1 - sqrt(12/(5n)) - 1/n > sqrt(3)/2 since sqrt(12/5e7)+1e-7 < 0.0003 < 1 - 0.8661
print("    and for n >= 10^7 since 1 - sqrt(12/(5n)) - 1/n >= 0.9996 > sqrt(3)/2")
# C60 (truncated icosahedron) check with exact integer characteristic polynomial is heavy; numeric spot check:
try:
    import numpy as np, networkx as nx, subprocess
    for n in (60,70):
        for l in subprocess.run(['buckygen','-d','-I','-g',f'{n}d'],capture_output=True).stdout.split():
            ev=np.linalg.eigvalsh(nx.to_numpy_array(nx.from_graph6_bytes(l))); sp=ev[ev>0].sum()
            print(f"C{n} (IPR): sum_pos = {sp:.6f}, n - floor(sqrt(12n/5)) - 1 = {n-isqrt(12*n//5)-1}")
except Exception as e: print("optional numeric spot check skipped:",e)
