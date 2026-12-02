#!/usr/bin/env python3
"""Graffiti 'Written on the Wall' #287: if girth >= 5 then the second smallest Laplacian eigenvalue a(G)
<= sum over vertices of 1/dualdeg(v), dualdeg(v) = mean degree of the neighbours of v.
Proof uses: (1) n >= 1 + Delta*delta for girth >= 5, (2) a(G) <= delta for non-complete G (Fiedler).
This script (stdlib only, exact rationals) checks the combinatorial facts on every labelled graph of girth >= 5
with no isolated vertices on n <= N vertices: n >= 1+Delta*delta, and sum 1/dual > delta (or = 2 for K2)."""
from fractions import Fraction
from itertools import combinations
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 7
def girth_ge5(n,adj):
    for u in range(n):
        for v in adj[u]:
            if v>u and adj[u]&adj[v]: return False        # triangle
    for u,v in combinations(range(n),2):
        if len(adj[u]&adj[v])>=2: return False             # 4-cycle
    return True
tot=0
for n in range(2,N+1):
    E=list(combinations(range(n),2)); cnt=0
    for mask in range(1<<len(E)):
        adj=[set() for _ in range(n)]
        for i,(u,v) in enumerate(E):
            if mask>>i&1: adj[u].add(v); adj[v].add(u)
        if any(not a for a in adj) or not girth_ge5(n,adj): continue
        deg=[len(a) for a in adj]; D,d=max(deg),min(deg)
        S=sum(Fraction(deg[v]*1,sum(deg[u] for u in adj[v])) for v in range(n))   # 1/dual = deg(v)/sum nbr degs
        assert n>=1+D*d, (n,adj)
        if n==2: assert S==2
        else: assert S>d, (n,adj,S,d)
        cnt+=1
    tot+=cnt; print(f"n={n}: {cnt} labelled graphs of girth>=5 without isolated vertices: n>=1+Delta*delta and sum 1/dual > delta  OK")
print("All checks passed. With Fiedler's a(G) <= kappa(G) <= delta (G not complete), a(G) < sum 1/dual; K2 gives equality 2=2.")
