"""Exact check of Theorem A: every tree T with n>=3 has gamma_t(T) <= (n + i(T))/2, i(T) = # isolated vertices of T[S], S = supports.
Also checks A(complement T) >= floor(n/2) and WoWII 342 itself. gamma_t by exact tree DP (tinv.gamma_t_tree) cross-checked by brute force for n<=10."""
import subprocess, networkx as nx, itertools, sys, math
from tinv import gamma_t_tree
def gt_brute(T):
    V=list(T)
    for k in range(1,len(V)+1):
        for D in itertools.combinations(V,k):
            Ds=set(D)
            if all(any(u in Ds for u in T[v]) for v in V): return k
def annih(d,m):
    s=k=0
    for x in sorted(d):
        if s+x<=m: s+=x; k+=1
        else: break
    return k
worst=-99; tight=0
for n in range(3,int(sys.argv[1])+1):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split()
    for g in out:
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        deg=dict(T.degree()); gt=gamma_t_tree(T)
        if n<=10: assert gt==gt_brute(T)
        S={u for v in T if deg[v]==1 for u in T[v]}; i=sum(1 for v in S if not any(u in S for u in T[v]))
        assert 2*gt<=n+i, (g,gt,n,i); worst=max(worst,2*gt-(n+i)); tight+=(2*gt==n+i)
        Ac=annih([n-1-deg[v] for v in T], n*(n-1)//2-(n-1)); assert Ac>=n//2
        assert gt<=Ac+math.ceil(i/2)
    print(f'n={n} trees={len(out)} OK (max 2gt-(n+i) so far {worst}, tight cases {tight})',flush=True)
print('ALL PASS')
