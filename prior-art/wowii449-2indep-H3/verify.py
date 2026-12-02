"""Independent exact check of WoW II 449: alpha_2(G) <= |V \\ H3| + ceil((|E(G[H3])|-1)/2).
(1) all connected graphs 4 <= n <= N via nauty geng, alpha_2 by exhaustive subset search;
(2) the subdivisions of all connected cubic graphs on 4..12 vertices (equality family), alpha_2 by
    branch-and-bound search. Also checks the intermediate 2|I∩H3| <= 2|(V\\H3)\\I| + e for a maximum I."""
import subprocess, sys
from fractions import Fraction
import math
GENG='/Users/GabeGoodhart/conjecture-hunt/tools/nauty2_8_9/geng'
def g6(s):
    d=[ord(c)-63 for c in s]; n=d[0]; bits=[]
    for x in d[1:]: bits+=[(x>>k)&1 for k in range(5,-1,-1)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
pc=lambda x: bin(x).count('1')
def alpha2_bb(n,adj):
    best=[0,0]
    def rec(v,I,size):
        if size+(n-v)<=best[0]: return
        if v==n: best[0]=size; best[1]=I; return
        # try include v
        ok=pc(adj[v]&I)<=1 and all(pc(adj[u]&I)==0 for u in range(n) if (I>>u)&1 and adj[v]>>u&1)
        if ok: rec(v+1,I|(1<<v),size+1)
        rec(v+1,I,size)
    rec(0,0,0); return best[0],best[1]
def check(n,adj,tag):
    deg=[pc(a) for a in adj]; H=sum(1<<v for v in range(n) if deg[v]>=3)
    e=sum(pc(adj[v]&H) for v in range(n) if H>>v&1)//2
    a,I=alpha2_bb(n,adj)
    L=((1<<n)-1)&~H
    assert 2*pc(I&H)<=2*pc(L&~I)+e, ('count',tag)
    rhs=pc(L)+math.ceil(Fraction(e-1,2))
    assert a<=rhs, ('449',tag,a,rhs)
    return a==rhs
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 9
tot=tight=0
for n in range(4,NMAX+1):
    L=subprocess.run([GENG,'-cq',str(n)],capture_output=True,text=True).stdout.split()
    for s in L:
        tight+=check(*g6(s),s); tot+=1
    print(f'n={n}: {len(L)} connected graphs OK',flush=True)
sub=subt=0
for k in range(4,13,2):
    L=subprocess.run([GENG,'-cq','-d3','-D3',str(k)],capture_output=True,text=True).stdout.split()
    for s in L:
        n,adj=g6(s); edges=[(i,j) for i in range(n) for j in range(i+1,n) if adj[i]>>j&1]
        N=n+len(edges); A=[0]*N
        for t,(i,j) in enumerate(edges):
            w=n+t; A[i]|=1<<w; A[w]|=1<<i; A[j]|=1<<w; A[w]|=1<<j
        subt+=check(N,A,'sub'+s); sub+=1
    print(f'subdivided cubic k={k}: {len(L)} OK',flush=True)
print(f'ALL PASS: {tot} connected graphs 4<=n<={NMAX} (equality {tight}); {sub} subdivided cubic graphs k<=12 (equality {subt})')
