"""Independent exact check of WoW 718: mean dual degree - mean degree <= scope of degree (max-min),
dual degree = mean degree of neighbours (BDF 1995 glossary). Exact Fractions; all connected graphs n<=9,
plus all graphs n<=8 with the convention dual(isolated)=0. Also reports the stars, where WoW says the sides are close."""
import subprocess, networkx as nx
from fractions import Fraction as F
def gap(G):
    n=G.number_of_nodes(); deg=dict(G.degree())
    dual=[F(sum(deg[u] for u in G[v]),deg[v]) if deg[v] else F(0) for v in G]
    lhs=F(sum(dual),n)-F(sum(deg.values()),n); rhs=max(deg.values())-min(deg.values())
    return rhs-lhs
tot=0; mn=None
for n in range(1,10):
    out=subprocess.run(['geng','-q','-c',str(n)],capture_output=True).stdout.split()
    for g in out:
        s=gap(nx.from_graph6_bytes(g)); assert s>=0,g; tot+=1; mn=s if mn is None or s<mn else mn
    print(f'connected n={n}: {len(out)} OK',flush=True)
for n in range(1,9):
    out=subprocess.run(['geng','-q',str(n)],capture_output=True).stdout.split()
    for g in out: assert gap(nx.from_graph6_bytes(g))>=0,g
    print(f'all graphs n={n}: {len(out)} OK',flush=True)
for n in (5,10,50,100): print('star',n,'slack',gap(nx.star_graph(n-1)))
print(f'ALL PASS: {tot} connected graphs n<=9 (min slack {mn}); all graphs n<=8')
