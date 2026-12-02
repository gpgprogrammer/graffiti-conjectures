"""Independent exact check of WoW 716: diam(G) - rad(G) <= matching number, all connected graphs n <= 9.
Matching number by exhaustive search for n <= 7 and cross-checked against networkx max-cardinality matching."""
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
import subprocess, itertools, networkx as nx, sys
def bfs(adj,s):
    d={s:0}; q=[s]
    for x in q:
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1; q.append(y)
    return d
def brute_mu(edges):
    best=0
    def rec(i,used,c):
        nonlocal best
        best=max(best,c)
        if c+ (len(edges)-i) <= best: return
        for j in range(i,len(edges)):
            u,v=edges[j]
            if u not in used and v not in used: rec(j+1,used|{u,v},c+1)
    rec(0,frozenset(),0); return best
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 9
total=0; tight=0
for n in range(1,NMAX+1):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    assert len(out)==CONNECTED[n], ('generator count mismatch', n, len(out), CONNECTED[n])
    for g in out:
        G=nx.from_graph6_bytes(g); adj={v:list(G[v]) for v in G}
        ecc=[max(bfs(adj,v).values()) for v in G]; D=max(ecc); r=min(ecc)
        mu=len(nx.max_weight_matching(G,maxcardinality=True))
        if n<=7: assert mu==brute_mu(list(G.edges())),g
        assert D-r<=mu,('COUNTEREXAMPLE',g); total+=1; tight+=(D-r==mu)
    print(f'n={n} connected graphs={len(out)} OK',flush=True)
print(f'ALL PASS: {total} connected graphs n<= {NMAX}; equality cases: {tight}')
