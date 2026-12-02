"""Independent exact check of WoW 795: Turan bound sum 1/(d+1) <= lower quotient (WoW 794) of the
degree sequence, for every graph (connected or not) on n <= 9 vertices, and for every nondecreasing
sequence of length <= 9 with entries <= 8 (the sequence lemma the proof uses). Exact Fractions."""
import subprocess, itertools, networkx as nx
from fractions import Fraction as F
def lower_quotient(seq):
    v=sorted(seq); it=0
    while v:
        v=v[1+v[0]:]; it+=1
    return it
def turan(seq): return sum(F(1,d+1) for d in seq)
tot=0
for n in range(1,10):
    out=subprocess.run(['geng','-q',str(n)],capture_output=True).stdout.split()
    for g in out:
        G=nx.from_graph6_bytes(g); s=[d for _,d in G.degree()]
        assert turan(s)<=lower_quotient(s),g; tot+=1
    print(f'n={n} graphs={len(out)} OK',flush=True)
cnt=0
for L in range(0,10):
    for seq in itertools.combinations_with_replacement(range(9),L):
        assert turan(seq)<=lower_quotient(seq),seq; cnt+=1
print(f'ALL PASS: {tot} graphs n<=9; {cnt} nondecreasing sequences')
