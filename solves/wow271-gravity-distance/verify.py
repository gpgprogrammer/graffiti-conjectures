"""Independent exact check of WoW 271: (mean gravity)(mean distance) <= sum of degrees, all connected
graphs 2 <= n <= 9, gravity(u,v)=deg u deg v/((n-1)d(u,v)) (WoW #348). Both averaging conventions
(n(n-1) distinct ordered pairs, and all n^2 matrix entries) and both mixed ones. Exact Fractions."""
import subprocess, networkx as nx
from fractions import Fraction as F
worst=F(0)
for n in range(2,10):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g); d=dict(nx.all_pairs_shortest_path_length(G)); deg=dict(G.degree())
        pairs=[(u,v) for u in G for v in G if u!=v]
        sg=sum(F(deg[u]*deg[v],(n-1)*d[u][v]) for u,v in pairs); sd=sum(d[u][v] for u,v in pairs)
        S=sum(deg.values())
        for a in (n*(n-1),n*n):
            for b in (n*(n-1),n*n):
                lhs=(sg/a)*(F(sd)/b); assert lhs<=S,(g,a,b)
                worst=max(worst,lhs/S)
    print(f'n={n} connected graphs={len(out)} OK',flush=True)
print(f'ALL PASS; max LHS/RHS = {worst} ({float(worst):.4f})')
