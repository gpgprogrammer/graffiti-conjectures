"""Independent exact check of WoW 854: average distance <= number of vertices in a mean interval
(interval [u,v] = {x : d(u,x)+d(x,v) = d(u,v)}, WoW 772). Checks the pairwise lemma d(u,v)+1 <= |[u,v]|
and both averaging conventions (distinct pairs; all n^2 pairs) with exact Fractions on
 (a) every fullerene with 20 <= n <= 60 (buckygen -d), and (b) every connected graph with n <= 8."""
# --- hardening (2026-12-02, after cross-model review): generator failures abort, and the number of
# graphs produced for each order is asserted against known counts (OEIS / independent census).
import subprocess as _sp
_orig_run=_sp.run
def _checked_run(*a,**k):
    k.setdefault('check',True)
    return _orig_run(*a,**k)
_sp.run=_checked_run
CONNECTED={1:1,2:1,3:2,4:6,5:21,6:112,7:853,8:11117,9:261080}          # OEIS A001349
TREES={2:1,3:1,4:2,5:3,6:6,7:11,8:23,9:47,10:106,11:235,12:551,13:1301,14:3159}  # OEIS A000055
GIRTH5={2:1,3:1,4:2,5:4,6:8,7:18,8:47,9:137,10:464,11:1793,12:8167}  # connected, girth >= 5
FULLERENES={20:1,22:0,24:1,26:1,28:2,30:3,32:6,34:6,36:15,38:17,40:40,42:45,44:89,46:116,48:199,50:271,52:437,54:580,56:924,58:1205,60:1812}  # OEIS A007894
# ---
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
    assert len(out)==FULLERENES[n], ('generator count mismatch', n, len(out), FULLERENES[n])
    for g in out:
        G=nx.from_graph6_bytes(g); assert G.number_of_nodes()==n and all(x==3 for _,x in G.degree())
        s=check(G); mn=s if mn is None or s<mn else mn; cnt+=1
    print(f'fullerenes n={n}: {len(out)} OK',flush=True)
for n in range(1,9):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    assert len(out)==CONNECTED[n], ('generator count mismatch', n, len(out), CONNECTED[n])
    for g in out:
        G=nx.from_graph6_bytes(g)
        if n>=2: check(G)
    print(f'connected graphs n={n}: {len(out)} OK',flush=True)
print(f'ALL PASS: {cnt} fullerenes (n=20..60), all connected graphs n<=8; min over fullerenes of (mean interval - avg dist) = {mn} ({float(mn):.4f})')
