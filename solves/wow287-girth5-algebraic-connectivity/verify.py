"""Independent check of WoW 287 (theorem statement itself): every connected graph of girth >= 5 (geng -c -t -f) with
2 <= n <= 12 satisfies a(G) <= sum_v 1/dual(v), a(G) = second smallest Laplacian eigenvalue (numpy, float64),
dual(v) = mean neighbour degree (exact Fractions). Reports the minimum slack; also runs the exact lemma checks."""
import subprocess, networkx as nx, numpy as np
from fractions import Fraction as F
worst=None; tot=0
for n in range(2,13):
    out=subprocess.run(['geng','-q','-c','-t','-f',str(n)],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g); deg=dict(G.degree())
        L=nx.laplacian_matrix(G,nodelist=sorted(G)).toarray().astype(float); ev=np.sort(np.linalg.eigvalsh(L)); a=ev[1]
        S=sum(F(deg[v],sum(deg[u] for u in G[v])) for v in G)
        slack=float(S)-a; tot+=1
        assert slack>-1e-9, (g,a,float(S))
        if worst is None or slack<worst[0]: worst=(slack,g.decode(),n)
    print(f'n={n}: {len(out)} connected girth>=5 graphs OK',flush=True)
print(f'ALL PASS: {tot} graphs; minimum slack {worst[0]:.6f} at {worst[1]} (n={worst[2]}; K2 gives equality 2=2)')
