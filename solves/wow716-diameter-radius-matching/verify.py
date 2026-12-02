"""Independent exact check of WoW 716: diam(G) - rad(G) <= matching number, all connected graphs n <= 9.
Matching number by exhaustive search for n <= 7 and cross-checked against networkx max-cardinality matching."""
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
    for g in out:
        G=nx.from_graph6_bytes(g); adj={v:list(G[v]) for v in G}
        ecc=[max(bfs(adj,v).values()) for v in G]; D=max(ecc); r=min(ecc)
        mu=len(nx.max_weight_matching(G,maxcardinality=True))
        if n<=7: assert mu==brute_mu(list(G.edges())),g
        assert D-r<=mu,('COUNTEREXAMPLE',g); total+=1; tight+=(D-r==mu)
    print(f'n={n} connected graphs={len(out)} OK',flush=True)
print(f'ALL PASS: {total} connected graphs n<= {NMAX}; equality cases: {tight}')
