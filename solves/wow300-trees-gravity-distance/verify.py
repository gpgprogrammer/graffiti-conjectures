"""Independent exact check of WoW 300: for trees, (mean distance)(mean gravity) <= n-1, gravity(u,v)=deg u deg v/((n-1)d(u,v)),
means over distinct ordered pairs AND over all n^2 matrix entries (both mixed conventions too). Exact Fractions, all trees n<=14."""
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
worst=F(0); tot=0
for n in range(2,15):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split()
    assert len(out)==TREES[n], ('generator count mismatch', n, len(out), TREES[n])
    for g in out:
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        assert nx.is_tree(T) and T.number_of_nodes()==n
        d=dict(nx.all_pairs_shortest_path_length(T)); deg=dict(T.degree())
        pairs=[(u,v) for u in T for v in T if u!=v]
        sg=sum(F(deg[u]*deg[v],(n-1)*d[u][v]) for u,v in pairs); sd=sum(d[u][v] for u,v in pairs)
        for a in (n*(n-1),n*n):
            for b in (n*(n-1),n*n):
                lhs=F(sd,a)*(sg/b); assert lhs<=n-1,(g,a,b); worst=max(worst,lhs/(n-1))
        tot+=1
    print(f'trees n={n}: {len(out)} OK',flush=True)
print(f'ALL PASS: {tot} trees n<=14; max LHS/(n-1) = {worst} ({float(worst):.4f}) (equality case K2)')
