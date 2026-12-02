"""Independent exact check of WoW 854: average distance <= number of vertices in a mean interval
(interval [u,v] = {x : d(u,x)+d(x,v) = d(u,v)}, WoW 772). Checks the pairwise lemma d(u,v)+1 <= |[u,v]|
and both averaging conventions (distinct pairs; all n^2 pairs) with exact Fractions on
 (a) every fullerene with 20 <= n <= 60 (buckygen -d), and (b) every connected graph with n <= 8."""
import subprocess, networkx as nx
from fractions import Fraction as F
def check(G):
    V=list(G); n=len(V); d=dict(nx.all_pairs_shortest_path_length(G))
    I={(u,v):sum(1 for x in V if d[u][x]+d[x][v]==d[u][v]) for u in V for v in V}
    for (u,v),c in I.items(): assert d[u][v]+1<=c
    off=[(u,v) for u in V for v in V if u!=v]
    a1=F(sum(d[u][v] for u,v in off),len(off)); m1=F(sum(I[p] for p in off),len(off))
    a2=F(sum(d[u][v] for u in V for v in V),n*n); m2=F(sum(I.values()),n*n)
    assert a1<=m1-1 and a2<=m2-1
    return m1-a1
mn=None; cnt=0
for n in range(20,61,2):
    out=subprocess.run(['buckygen','-q','-d','-g',f'{n}d'],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g); assert G.number_of_nodes()==n and all(x==3 for _,x in G.degree())
        s=check(G); mn=s if mn is None or s<mn else mn; cnt+=1
    print(f'fullerenes n={n}: {len(out)} OK',flush=True)
for n in range(1,9):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g)
        if n>=2: check(G)
    print(f'connected graphs n={n}: {len(out)} OK',flush=True)
print(f'ALL PASS: {cnt} fullerenes (n=20..60), all connected graphs n<=8; min over fullerenes of (mean interval - avg dist) = {mn} ({float(mn):.4f})')
