"""Independent exact check of WoW 271: (mean gravity)(mean distance) <= sum of degrees, all connected
graphs 2 <= n <= 9, gravity(u,v)=deg u deg v/((n-1)d(u,v)) (WoW #348). Both averaging conventions
(n(n-1) distinct ordered pairs, and all n^2 matrix entries) and both mixed ones. Exact Fractions."""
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
worst=F(0)
for n in range(2,10):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    assert len(out)==CONNECTED[n], ('generator count mismatch', n, len(out), CONNECTED[n])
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
