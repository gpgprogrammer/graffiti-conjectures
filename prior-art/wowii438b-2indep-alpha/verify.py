"""Independent exact check of WoW II 438b: alpha_2(G) <= alpha(G) + alpha(G[V-H2]) + |E(G[H2])|
(H2 = vertices of degree <= 2) on all connected graphs with 4 <= n <= N (nauty geng; all three
independence-type numbers by one exhaustive pass over vertex subsets). Also checks the stronger
statement with H2 replaced by EVERY vertex set A for n <= 6."""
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
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 9
tot=tight=0
for n in range(4,NMAX+1):
    L=subprocess.run([GENG,'-cq',str(n)],capture_output=True,text=True).stdout.split()
    for s in L:
        _,adj=g6(s); full=(1<<n)-1
        a2=0; indeps=[]
        for I in range(1<<n):
            mx=max((pc(adj[v]&I) for v in range(n) if I>>v&1),default=0)
            if mx<=1: a2=max(a2,pc(I))
            if mx==0: indeps.append(I)
        alpha=max(pc(I) for I in indeps)
        def alpha_on(S): return max(pc(I) for I in indeps if I&~S==0)
        def eA(A): return sum(pc(adj[v]&A) for v in range(n) if A>>v&1)//2
        H2=sum(1<<v for v in range(n) if pc(adj[v])<=2)
        rhs=alpha+alpha_on(full&~H2)+eA(H2)
        assert a2<=rhs, ('438b',s,a2,rhs)
        tight+=a2==rhs; tot+=1
        if n<=6:
            for A in range(1<<n):
                assert a2<=alpha+alpha_on(full&~A)+eA(A), ('anyA',s,A)
    print(f'n={n}: {len(L)} connected graphs OK',flush=True)
print(f'ALL PASS: {tot} connected graphs, 4<=n<={NMAX} (equality {tight}); arbitrary A checked for n<=6')
