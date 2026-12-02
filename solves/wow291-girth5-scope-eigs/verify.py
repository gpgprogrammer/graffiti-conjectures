"""Independent check of WoW 291: every connected graph of girth >= 5 (geng -c -t -f), 2 <= n <= 12:
scope(positive adjacency eigenvalues) <= size / mean gravity, gravity(u,v)=deg u deg v/((n-1)d(u,v)) (exact Fractions),
mean over distinct ordered pairs AND over all n^2 entries. Eigenvalues numpy float64; reports minimum slack."""
import subprocess, networkx as nx, numpy as np
from fractions import Fraction as F
worst=None; tot=0
for n in range(2,13):
    out=subprocess.run(['geng','-q','-c','-t','-f',str(n)],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g); deg=dict(G.degree()); m=G.number_of_edges()
        ev=np.linalg.eigvalsh(nx.to_numpy_array(G,nodelist=sorted(G))); pos=ev[ev>1e-9]
        scope=pos.max()-pos.min()
        d=dict(nx.all_pairs_shortest_path_length(G))
        sg=sum(F(deg[u]*deg[v],(n-1)*d[u][v]) for u in G for v in G if u!=v)
        for denom in (n*(n-1),n*n):
            rhs=float(F(m)/(sg/denom)); slack=rhs-scope; tot+=1
            assert slack>-1e-9,(g,denom,scope,rhs)
            if worst is None or slack<worst[0]: worst=(slack,g.decode(),n,denom)
    print(f'n={n}: {len(out)} connected girth>=5 graphs OK',flush=True)
print(f'ALL PASS: {tot} (graph, convention) checks; minimum slack {worst[0]:.6f} at {worst[1]} (n={worst[2]}, denominator {worst[3]})')
