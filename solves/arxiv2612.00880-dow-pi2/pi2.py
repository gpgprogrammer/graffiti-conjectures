"""Exact count of leximin DOWs of size n with pattern recurrence index 2 (arXiv 2612.00880, Conj 6.1).
PI(w)=1 iff w = aa or a a^R with a a permutation word (u=v=z empty).  PI(w)=2 iff PI(w)!=1 and w reduces in one
step to a PI-1 word, i.e. w = u b v b z (or u b v b^R z) with uvz a PI-1 word and b a word of k new distinct symbols.
Relabelling the k new symbols does not change the class, so b = (new symbols in a fixed order)."""
import sys
def canon(w):
    m={}; out=[]
    for s in w:
        if s not in m: m[s]=len(m)+1
        out.append(m[s])
    return tuple(out)
def pi1_words(n):
    a=tuple(range(1,n+1)); return {canon(a+a), canon(a+a[::-1])}
def is_pi1(w):
    n=len(w)//2; a=w[:n]; return w[n:]==a or w[n:]==a[::-1]
def pi2(n):
    S=set()
    for k in range(1,n):
        b=tuple(range(1000,1000+k))
        for base in pi1_words(n-k):
            L=len(base)
            for p in range(L+1):
                for q in range(p,L+1):
                    for bb in (b,b[::-1]):
                        w=base[:p]+b+base[p:q]+bb+base[q:]
                        c=canon(w)
                        if not is_pi1(c): S.add(c)
    return S
f=lambda n: (7*n**3-18*n**2-7*n+30)//3
if __name__=='__main__':
  for n in range(2,int(sys.argv[1])+1):
    c=len(pi2(n)); print(n,c,'formula',f(n) if n>=3 else '-', '' if n<3 or c==f(n) else '<<< MISMATCH',flush=True)
