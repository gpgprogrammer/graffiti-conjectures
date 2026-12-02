"""Independent exact check of WoW II 393b, 393c and 397c (2-domination upper bounds).
Pure Python + nauty geng. gamma_2 and gamma(G^2) by exhaustive subset search (bitmasks).
393b/393c are also checked for EVERY vertex set P on n <= 6 (the Lean theorem is for any P)."""
import subprocess, sys, itertools
GENG='/Users/GabeGoodhart/conjecture-hunt/tools/nauty2_8_9/geng'
def g6(s):
    d=[ord(c)-63 for c in s]; n=d[0]; bits=[]
    for x in d[1:]: bits+= [(x>>k)&1 for k in range(5,-1,-1)]
    adj=[0]*n; k=0
    for j in range(1,n):
        for i in range(j):
            if bits[k]: adj[i]|=1<<j; adj[j]|=1<<i
            k+=1
    return n,adj
pc=lambda x: bin(x).count('1')
def gamma2(n,adj):
    best=n
    for D in range(1<<n):
        c=pc(D)
        if c>=best: continue
        if all((D>>v)&1 or pc(adj[v]&D)>=2 for v in range(n)): best=c
    return best
def gamma_sq(n,adj):
    sq2=[0]*n
    for v in range(n):
        m=adj[v]|(1<<v)
        for u in range(n):
            if adj[v]>>u&1: m|=adj[u]
        sq2[v]=m
    best=n
    for F in range(1,1<<n):
        c=pc(F)
        if c>=best: continue
        if all(sq2[v]&F for v in range(n)): best=c
    return best
def N(adj,X,n): 
    m=0
    for v in range(n):
        if adj[v]&X: m|=1<<v
    return m
def bounds(n,adj,P):
    full=(1<<n)-1; S=N(adj,P,n); NS=N(adj,S,n)
    eS=sum(pc(adj[v]&S) for v in range(n) if S>>v&1)//2
    b393b=pc(full&~NS)+eS+sum(1 for v in range(n) if pc(adj[v]&S)==1)
    b393c=pc(full&~NS)+pc(S)+sum(1 for v in range(n) if pc(adj[v]&(S|P))==1)
    return b393b,b393c,S
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 8
tot=0; tight={'393b':0,'393c':0,'397c':0}
for n in range(3,NMAX+1):
    L=subprocess.run([GENG,'-cq',str(n)],capture_output=True,text=True).stdout.split()
    for s in L:
        n_,adj=g6(s); g2=gamma2(n,adj)
        P=sum(1<<v for v in range(n) if pc(adj[v])==1)
        b,c,S=bounds(n,adj,P); d=pc(((1<<n)-1)&~S)+gamma_sq(n,adj)
        assert g2<=b, ('393b',s); assert g2<=c, ('393c',s); assert g2<=d, ('397c',s)
        tight['393b']+=g2==b; tight['393c']+=g2==c; tight['397c']+=g2==d
        if n<=6:
            for Q in range(1<<n):
                b,c,_=bounds(n,adj,Q); assert g2<=b and g2<=c, ('anyP',s,Q)
        tot+=1
    print(f'n={n}: {len(L)} connected graphs OK',flush=True)
print(f'ALL PASS: {tot} connected graphs, 3<=n<={NMAX}; 393b/393c also for all 2^n vertex sets P when n<=6; equality cases {tight}')
