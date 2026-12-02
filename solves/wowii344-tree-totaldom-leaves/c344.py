"""WoWII 344: gamma_t <= A(compl T) - 1 + K, K = #components of <S u L>. Proof steps checked exactly:
(a) i <= K; (b) K==1 => every non-leaf vertex is a support; (c) K>=2 => floor((n+i)/2) <= floor(n/2)-1+K;
(d) K==1 => gamma_t <= floor(n/2) unless T=P3; (e) the conjecture itself (with A of the complement). All trees 3<=n<=N."""
import subprocess, networkx as nx, sys
from tinv import gamma_t_tree
def annih(d,m):
    s=k=0
    for x in sorted(d):
        if s+x<=m: s+=x; k+=1
        else: break
    return k
for n in range(3,int(sys.argv[1])+1):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split(); tight=0
    for g in out:
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        deg=dict(T.degree()); gt=gamma_t_tree(T)
        L={v for v in T if deg[v]==1}; S={u for v in L for u in T[v]}
        i=sum(1 for v in S if not any(u in S for u in T[v]))
        K=nx.number_connected_components(T.subgraph(S|L))
        assert i<=K
        if K==1:
            assert set(T)==S|L
            assert gt<=n//2 or n==3
        else:
            assert (n+i)//2 <= n//2-1+K
        Ac=annih([n-1-deg[v] for v in T], n*(n-1)//2-(n-1))
        assert gt<=Ac-1+K; tight+=(gt==Ac-1+K)
    print(f'n={n} trees={len(out)} all steps OK, conjecture tight in {tight}',flush=True)
print('ALL PASS')
