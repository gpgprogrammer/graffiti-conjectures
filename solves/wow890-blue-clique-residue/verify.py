#!/usr/bin/env python3
"""Graffiti WoW #890 (regular connected triangle-free G; class P = triangle-free graphs, WoW #822):
blue clique number >= residue of the complement of the blue graph.
Blue pair = non-adjacent x,y with G+xy still triangle-free = non-adjacent pair with no common neighbour (distance >= 3).
So complement(B(G)) = G^2 and blue clique number = alpha(G^2); the claim is residue(G^2) <= alpha(G^2), i.e. the
Favaron–Mahéo–Saclé theorem 'residue <= independence number' (WoW #69) applied to G^2.
This script checks it (and the identity complement(B) = G^2) on every connected regular triangle-free graph with
degree 2..4 and n <= N, using nauty's geng. Standard library + geng only."""
import subprocess, sys
from itertools import combinations
N=int(sys.argv[1]) if len(sys.argv)>1 else 14
def g6(s):
    n=ord(s[0])-63; bits=[]
    for c in s[1:]: bits+=[((ord(c)-63)>>(5-i))&1 for i in range(6)]
    adj=[set() for _ in range(n)]; k=0
    for j in range(n):
        for i in range(j):
            if bits[k]: adj[i].add(j); adj[j].add(i)
            k+=1
    return n,adj
def residue(deg):
    D=sorted(deg,reverse=True)
    while D and D[0]>0:
        p=D.pop(0)
        for i in range(p): D[i]-=1
        D.sort(reverse=True)
    return len(D)
def alpha(n,adj):
    best=0
    def rec(c,s):
        nonlocal best
        if not c: best=max(best,s); return
        if s+len(c)<=best: return
        v=min(c); rec(c-{v}-adj[v],s+1); rec(c-{v},s)
    rec(set(range(n)),0); return best
tot=0
for d in (2,3,4):
    for n in range(d+1,N+1):
        if n*d%2: continue
        out=subprocess.run(['geng','-q','-c','-t',f'-d{d}',f'-D{d}',str(n)],capture_output=True,text=True).stdout.split()
        for s in out:
            n_,adj=g6(s)
            blue={(x,y) for x,y in combinations(range(n),2) if y not in adj[x] and not (adj[x]&adj[y])}
            sq=[set() for _ in range(n)]
            for x,y in combinations(range(n),2):
                if (x,y) not in blue: sq[x].add(y); sq[y].add(x)
            # identity: complement of blue graph == G^2
            assert all(sq[x]=={y for y in range(n) if y!=x and (y in adj[x] or adj[x]&adj[y])} for x in range(n))
            r=residue([len(sq[x]) for x in range(n)]); w=alpha(n,sq)
            assert w>=r,(s,w,r); tot+=1
print(f"checked {tot} connected regular triangle-free graphs (degree 2..4, n <= {N}): blue clique number >= residue(complement of blue graph)")
