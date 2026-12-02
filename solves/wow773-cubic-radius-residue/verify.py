"""WoW 773: connected cubic G  =>  radius(G) <= (n - residue(G))/2.
(1) exhaustive over all connected cubic graphs n<=20 (geng), residue by Havel-Hakimi (not the FMS formula);
(2) diamond necklaces: equality for n = 0 mod 8 (so the bound is sharp);
(3) the integer step of the proof: floor((N-2)/2)+1 == floor(N/2)."""
import subprocess, numpy as np, math, networkx as nx, sys
from core import decode_g6
def residue(deg):
    D=sorted(deg,reverse=True)
    while D and D[0]>0:
        p=D.pop(0)
        for i in range(p): D[i]-=1
        D.sort(reverse=True)
    return len(D)
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 20
for n in range(4,NMAX+1,2):
    res=residue([3]*n); assert res==math.ceil(n/4)
    out=subprocess.run(['geng','-q','-c','-d3','-D3',str(n)],capture_output=True).stdout.split(b'\n')[:-1]
    worst=-10**9; cnt=0
    for s in range(0,len(out),20000):
        A,_=decode_g6(out[s:s+20000],n); B=A.astype(np.uint8)
        D=np.where(A>0,1,0).astype(np.int16); reach=A.astype(bool)|np.eye(n,dtype=bool)[None]; dd=1
        while True:
            dd+=1; nxt=(reach.astype(np.uint8)@B).astype(bool)&~reach
            if not nxt.any(): break
            D[nxt]=dd; reach|=nxt
        assert reach.all()
        rad=D.max(2).min(1); worst=max(worst,int((2*rad-(n-res)).max())); cnt+=len(A)
    assert worst<=0, ('COUNTEREXAMPLE', n)
    print(f'n={n:2d}  graphs={cnt:7d}  residue={res}  max(2*rad-(n-res))={worst}  OK',flush=True)
def necklace(k):
    G=nx.Graph()
    for i in range(k):
        a,b,c,d=[(i,j) for j in range(4)]
        G.add_edges_from([(a,b),(a,c),(b,c),(b,d),(c,d),(d,((i+1)%k,0))])
    return G
for k in range(2,41,2):
    G=necklace(k); n=4*k; assert all(d==3 for _,d in G.degree())
    assert 2*nx.radius(G)==n-residue([3]*n)
print('diamond necklaces k=2..40 even: equality radius=(n-residue)/2 holds')
for N in range(2,10**6): assert (N-2)//2+1==N//2
print('integer step OK')
