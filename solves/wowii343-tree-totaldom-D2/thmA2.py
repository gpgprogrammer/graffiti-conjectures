"""Exact check: Theorem A' gamma_t(T) <= (n + j(T))/2, j = # isolated supports of degree 2 (trees, n>=3);
lemma j <= c(T[D2]) for non-path trees; WoWII 343: gamma_t <= A(complement) + ceil(c/2) when D2 nonempty."""
import subprocess, networkx as nx, math, sys
from tinv import gamma_t_tree
def annih(d,m):
    s=k=0
    for x in sorted(d):
        if s+x<=m: s+=x; k+=1
        else: break
    return k
tight=0; worst=-99; w343=-99
for n in range(3,int(sys.argv[1])+1):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split()
    for g in out:
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        deg=dict(T.degree()); gt=gamma_t_tree(T)
        S={u for v in T if deg[v]==1 for u in T[v]}
        j=sum(1 for v in S if deg[v]==2 and not any(u in S for u in T[v]))
        assert 2*gt<=n+j,(g,gt,n,j); worst=max(worst,2*gt-n-j); tight+=(2*gt==n+j)
        D2=[v for v in T if deg[v]==2]
        if D2:
            c=nx.number_connected_components(T.subgraph(D2))
            if max(deg.values())>2: assert j<=c,(g,j,c)
            Ac=annih([n-1-deg[v] for v in T], n*(n-1)//2-(n-1))
            assert gt<=Ac+math.ceil(c/2),(g,'343'); w343=max(w343,gt-(Ac+math.ceil(c/2)))
    print(f'n={n} trees={len(out)} OK  max(2gt-n-j)={worst} tight={tight}  max(gt-RHS343)={w343}',flush=True)
print('ALL PASS')
