"""WoWII 381: gamma_t(T) >= iso(<N(S)>)/(Delta(S)-1), Delta(S)=max degree (in T) of a support vertex. Proof steps checked:
(1) I (isolates of <N(S)>) contains no support and every v in I is adjacent only to isolated supports (support-wise),
(2) |I| <= (Delta(S)-1)*|S_iso| + (gamma_t - |S|)   [the inequality the proof establishes], (3) the conjecture."""
import subprocess, networkx as nx, sys
from tinv import gamma_t_tree
from fractions import Fraction as F
for n in range(3,int(sys.argv[1])+1):
    out=subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split(); tight=0
    for g in out:
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        deg=dict(T.degree()); gt=gamma_t_tree(T)
        S={u for v in T if deg[v]==1 for u in T[v]}
        Siso={s for s in S if not any(u in S for u in T[s])}
        NS={u for s in S for u in T[s]}
        I={v for v in NS if not any(u in NS for u in T[v])}
        assert not (I & S)
        for v in I: assert {u for u in T[v] if u in S} <= Siso and any(u in Siso for u in T[v])
        dS=max(deg[s] for s in S); assert dS>=2
        assert len(I) <= (dS-1)*len(Siso) + (gt-len(S)), g
        assert F(len(I),dS-1) <= gt; tight+=(F(len(I),dS-1)==gt)
    print(f'n={n} trees={len(out)} steps OK, conjecture tight {tight}',flush=True)
print('ALL PASS')
