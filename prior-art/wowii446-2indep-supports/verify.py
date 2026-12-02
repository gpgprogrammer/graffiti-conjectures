"""Independent exact check of WoW II 446: alpha_2(G) <= pN(A) + |V \\ S| on all connected graphs
with 4 <= n <= N (nauty geng; alpha_2 by exhaustive subset search). Also checks the proof's key
intermediate claim alpha_2 <= n - |S2| (S2 = supports with >= 2 pendant neighbours)."""
import subprocess, sys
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
def alpha2(n,adj):
    best=0
    for I in range(1<<n):
        c=pc(I)
        if c>best and all(not(I>>v&1) or pc(adj[v]&I)<=1 for v in range(n)): best=c
    return best
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 9
tot=0; tight=0
for n in range(4,NMAX+1):
    L=subprocess.run([GENG,'-cq',str(n)],capture_output=True,text=True).stdout.split()
    for s in L:
        _,adj=g6(s); deg=[pc(a) for a in adj]; dmin=min(deg)
        A=sum(1<<v for v in range(n) if deg[v]==dmin)
        P=sum(1<<v for v in range(n) if deg[v]==1)
        S=sum(1<<v for v in range(n) if adj[v]&P)
        S2=sum(1<<v for v in range(n) if pc(adj[v]&P)>=2)
        pN=sum(1 for v in range(n) if pc(adj[v]&A)==1)
        a=alpha2(n,adj); rhs=pN+n-pc(S)
        assert a<=n-pc(S2), ('lemma',s)
        assert a<=rhs, ('446',s,a,rhs)
        tight+=a==rhs; tot+=1
    print(f'n={n}: {len(L)} connected graphs OK',flush=True)
print(f'ALL PASS: {tot} connected graphs, 4<=n<={NMAX}; equality in {tight}')
