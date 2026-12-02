"""Computer-assisted proof of arXiv 2612.00880 Conj 6.1: #leximin DOWs of size n with PI=2 = 7/3 n^3 - 6 n^2 - 7/3 n + 10 (n>=3).
DOW (up to relabelling) = perfect matching on positions 0..2n-1.  RUN = maximal interval of positions [i,i+s) whose partners
form an interval traversed monotonically (+1 'L' ladder or -1 'R' rainbow); size-1 runs have no orientation.
Every matching = reduced skeleton (matching of runs) + sizes + orientations. We enumerate skeletons with <= RMAX runs,
build representatives, check the run structure is exactly the skeleton (maximality), compute PI by exhaustive search,
and count size vectors."""
import itertools, sys
from functools import lru_cache
import sympy as sp

def word_from_pairs(pairs, N):
    w=[0]*N
    for lab,(a,b) in enumerate(pairs,1): w[a]=lab; w[b]=lab
    return tuple(w)
def canon(w):
    m={}; out=[]
    for s in w:
        if s not in m: m[s]=len(m)+1
        out.append(m[s])
    return tuple(out)
def partner(w):
    pos={}
    for i,s in enumerate(w): pos.setdefault(s,[]).append(i)
    p=[0]*len(w)
    for s,(a,b) in pos.items(): p[a]=b; p[b]=a
    return p
def runs(w):
    """maximal runs as list of (start,length,dir) over positions; each chord-run appears twice (both sides)."""
    p=partner(w); n=len(w); out=[]; i=0
    while i<n:
        j=i
        # extend: positions j,j+1 in same run if p[j+1]-p[j] = d constant (+1 or -1) and |d|==1
        d=None
        while j+1<n and abs(p[j+1]-p[j])==1 and (d is None or p[j+1]-p[j]==d) and not (p[j+1]==j or p[j]==j+1):
            d=p[j+1]-p[j]; j+=1
        out.append((i,j-i+1,d)); i=j+1
    return out
def nruns(w): return len(runs(w))//2

@lru_cache(maxsize=None)
def PI(w):
    if not w: return 0
    n=len(w); best=n
    pos={}
    for i,s in enumerate(w): pos.setdefault(s,[]).append(i)
    # all pattern occurrences: block [i,i+k) and [j,j+k) (j>=i+k) with w[j:j+k]==w[i:i+k] (repeat) or reversed (return)
    for k in range(1,n//2+1):
        for i in range(0,n-k+1):
            a=w[i:i+k]
            if len(set(a))<k: continue
            for j in range(i+k,n-k+1):
                b=w[j:j+k]
                if b==a or b==a[::-1]:
                    r=w[:i]+w[i+k:j]+w[j+k:]
                    best=min(best,1+PI(canon(r)))
                    if best==1: return 1
    return best

def skeletons(r):
    pts=list(range(2*r))
    def matchings(s):
        if not s: yield []; return
        a=s[0]
        for t in s[1:]:
            rest=[x for x in s if x not in (a,t)]
            for m in matchings(rest): yield [(a,t)]+m
    yield from matchings(pts)

def build(skel, sizes, orients):
    """skel: list of (a,b) super-endpoint pairs a<b; sizes per chord; orient 'L'/'R'. Returns word."""
    # super-endpoint order 0..2r-1; each super endpoint expands to a block of 'size' positions
    order=sorted([(a,c) for c,(a,b) in enumerate(skel)]+[(b,c) for c,(a,b) in enumerate(skel)])
    start={}; pos=0
    for e,c in order: start[e]=pos; pos+=sizes[c]
    pairs=[]
    for c,(a,b) in enumerate(skel):
        s=sizes[c]
        for t in range(s):
            u=start[a]+t; v=start[b]+(t if orients[c]=='L' else s-1-t)
            pairs.append((u,v))
    return canon(word_from_pairs(pairs,pos))

RMAX=int(sys.argv[1]) if len(sys.argv)>1 else 4
classes=[]; checks=0
for r in range(1,RMAX+1):
    for skel in skeletons(r):
        for ones in itertools.product((True,False),repeat=r):
            big=[c for c in range(r) if not ones[c]]
            for ori in itertools.product('LR',repeat=len(big)):
                orients=['L']*r
                for c,o in zip(big,ori): orients[c]=o
                res=set(); ok=True
                for sz in (2,3):
                    sizes=[1 if ones[c] else sz for c in range(r)]
                    w=build(skel,sizes,orients)
                    if nruns(w)!=r: ok=False; break
                    res.add(PI(w)); checks+=1
                if not ok: continue
                assert len(res)==1,(skel,ones,orients,res)
                if res=={2}: classes.append((r-len(big),len(big),r))
from math import comb
def count(N):
    tot=0
    for u,t,r in classes:
        if t==0: tot+= (1 if N==u else 0)
        else:
            if N-u-t-1>=t-1>=0: tot+=comb(N-u-t-1,t-1)
    return tot
f=lambda N:(7*N**3-18*N**2-7*N+30)//3
print('runs<=',RMAX,'PI=2 classes',len(classes),'checks',checks)
print('by #runs:',{r:sum(1 for c in classes if c[2]==r) for r in range(1,RMAX+1)})
print('skeleton count vs formula, n=3..40:', all(count(N)==f(N) for N in range(3,41)))
print('first values', [count(N) for N in range(2,12)])
n=sp.symbols('n')
poly=sum(sp.expand_func(sp.binomial(n-u-t-1,t-1)) for u,t,r in classes if t>=1)
poly=sp.expand(sp.simplify(sp.combsimp(poly)))
print('symbolic polynomial (valid once all binomials are in range):',poly)
print('equals 7/3 n^3 - 6 n^2 - 7/3 n + 10 ?', sp.expand(poly-(sp.Rational(7,3)*n**3-6*n**2-sp.Rational(7,3)*n+10))==0)
print('max u+t over classes (polynomial valid for n >=):', max(u+2*t for u,t,r in classes))
