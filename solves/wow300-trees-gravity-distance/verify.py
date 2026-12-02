"""Independent exact check of WoW 300: for trees, (mean distance)(mean gravity) <= n-1, gravity(u,v)=deg u deg v/((n-1)d(u,v)),
means over distinct ordered pairs AND over all n^2 matrix entries (both mixed conventions too). Exact Fractions, all trees n<=14."""
import subprocess, networkx as nx
from fractions import Fraction as F
worst=F(0); tot=0
for n in range(2,15):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split()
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
