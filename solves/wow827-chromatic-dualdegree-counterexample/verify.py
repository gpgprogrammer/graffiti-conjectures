"""Independent exact check of the WoW 827 counterexample G = K8 + K3 + bridge (11 vertices):
chi(G) = 8 (exhaustive: no proper 7-colouring; explicit 8-colouring), average dual degree = 131/22 (exact Fractions),
number of positive adjacency eigenvalues = 2 (exact: sympy charpoly + Descartes/Sturm count, and exact LDL^T inertia over Q).
Then 8 > 131/22 + 2 = 175/22."""
import itertools, networkx as nx, sympy as sp
from fractions import Fraction as F
G=nx.Graph(); G.add_nodes_from(range(11))
G.add_edges_from(itertools.combinations(range(8),2)); G.add_edges_from(itertools.combinations(range(8,11),2)); G.add_edge(0,8)
assert nx.is_connected(G) and G.number_of_edges()==28+3+1
# chromatic number
def colorable(k):
    order=sorted(G,key=lambda v:-G.degree(v)); col={}
    def bt(i):
        if i==len(order): return True
        v=order[i]
        for c in range(k):
            if all(col.get(u)!=c for u in G[v]): col[v]=c; 
            else: continue
            if bt(i+1): return True
            del col[v]
        return False
    return bt(0)
assert colorable(8) and not colorable(7); chi=8
deg=dict(G.degree()); avgdual=sum(F(sum(deg[u] for u in G[v]),deg[v]) for v in G)/11
assert avgdual==F(131,22)
A=sp.Matrix(nx.to_numpy_array(G,nodelist=range(11)).astype(int))
x=sp.symbols('x'); p=A.charpoly(x).as_expr()
npos=sp.Poly(p,x).count_roots(0,sp.oo)-(1 if p.subs(x,0)==0 else 0)
# exact inertia by symmetric Gaussian elimination with pivoting over Q (LDL^T on a congruent matrix)
M=[[F(int(A[i,j])) for j in range(11)] for i in range(11)]; pos=neg=0; n=11
idx=list(range(n))
Mx=[row[:] for row in M]
while idx:
    piv=next((i for i in idx if Mx[i][i]!=0),None)
    if piv is None:
        # find i,j with Mx[i][j]!=0 -> congruence: add row/col j to i
        pr=next(((i,j) for i in idx for j in idx if i!=j and Mx[i][j]!=0),None)
        if pr is None: break
        i,j=pr
        for k in range(n): Mx[i][k]+=Mx[j][k]
        for k in range(n): Mx[k][i]+=Mx[k][j]
        continue
    d=Mx[piv][piv]; pos+=d>0; neg+=d<0
    for i in idx:
        if i!=piv and Mx[i][piv]!=0:
            f=Mx[i][piv]/d
            for k in range(n): Mx[i][k]-=f*Mx[piv][k]
            for k in range(n): Mx[k][i]-=f*Mx[k][piv]
    idx.remove(piv)
assert npos==2 and pos==2, (npos,pos,neg)
print('chi =',chi,' avg dual degree =',avgdual,' n+ =',npos,'(charpoly) =',pos,'(LDL inertia), n- =',neg)
print('chi > avgdual + n+ :', chi, '>', avgdual+npos, '=', float(avgdual+npos), '->', chi>avgdual+npos)
assert chi>avgdual+npos
print('ALL PASS: WoW 827 counterexample verified exactly')
