"""Machine check of the inductive step of Theorem A (gamma_t(T) <= (n+i(T))/2, trees n>=3).
For every tree with n<=N, apply the rule the proof prescribes and verify its two claims:
gamma_t(T) <= gamma_t(T') + k  and  (n'-n)/2 + k + (i(T')-i(T))/2 <= 0, with n'>=3 (else n<=8, base)."""
import subprocess, networkx as nx, sys
from tinv import gamma_t_tree
def i_of_old(T):
    deg=dict(T.degree()); S={u for v in T if deg[v]==1 for u in T[v]}
    return sum(1 for v in S if not any(u in S for u in T[v]))
def i_of(T):
    deg=dict(T.degree()); S={u for v in T if deg[v]==1 for u in T[v]}
    return sum(1 for v in S if deg[v]==2 and not any(u in S for u in T[v]))
def longest_path(T):
    a=max(nx.single_source_shortest_path_length(T,next(iter(T))).items(),key=lambda x:x[1])[0]
    dist=nx.single_source_shortest_path(T,a); b=max(dist,key=lambda x:len(dist[x]))
    return dist[b]  # a ... b
def rule(T):
    n=T.number_of_nodes(); deg=dict(T.degree())
    if nx.diameter(T)<=3: return ('base-diam',None,0)
    # R1: support with >=2 leaves
    for u in T:
        lv=[x for x in T[u] if deg[x]==1]
        if len(lv)>=2: return ('R1',[lv[0]],0)
    P=longest_path(T); v0,v1,v2,v3,v4=P[0],P[1],P[2],P[3],P[4]
    # children of v2 (all neighbours except v3)
    ch=[x for x in T[v2] if x!=v3]
    leaves=[x for x in ch if deg[x]==1]; pend=[x for x in ch if deg[x]==2 and any(deg[y]==1 for y in T[x])]
    assert len(leaves)+len(pend)==len(ch), 'unexpected child type'
    if len(pend)>=2:
        u1=[x for x in pend if x!=v1][0]; u0=[y for y in T[u1] if deg[y]==1][0]
        return ('R2',[u0,u1],1)
    a=len(leaves)
    S={u for v in T if deg[v]==1 for u in T[v]}
    if a==1:
        w=leaves[0]
        if v3 in S: return ("R3'",[v0,v1],1)
        if deg[v3]>=3: return ('R3a',[v0,v1,v2,w],2)
        return ('R3b',[v0,v1,v2,w,v3],2)
    # a==0
    xs=[y for y in T[v3] if deg[y]==1]
    iso_v3 = v3 in S and not any(u in S for u in T[v3])
    if deg[v3]==3 and iso_v3 and xs:
        x=xs[0]
        if deg[v4]>=3: return ('R4c1',[v0,v1,v2,v3,x],3)
        return ('R4c2',[v0,v1,v2,v3,x,v4],3)
    if deg[v3]>=3: return ('R4a',[v0,v1,v2],2)
    return ('R4b',[v0,v1,v2,v3],2)
N=int(sys.argv[1]); from collections import Counter; used=Counter(); bad=0
for n in range(3,N+1):
    for g in subprocess.run(['gentreeg','-q',str(n)],capture_output=True).stdout.split():
        T=nx.from_sparse6_bytes(g) if g.startswith(b':') else nx.from_graph6_bytes(g)
        name,rem,k=rule(T); used[name]+=1
        if rem is None: continue
        T2=T.copy(); T2.remove_nodes_from(rem); n2=T2.number_of_nodes()
        assert nx.is_tree(T2)
        if n2<3:
            assert n<=8, (name,g); continue
        g1=gamma_t_tree(T); g2=gamma_t_tree(T2); i1=i_of(T); i2=i_of(T2)
        ok1 = g1<=g2+k
        ok2 = (n2-n) + 2*k + (i2-i1) <= 0
        if not (ok1 and ok2): bad+=1; print('FAIL',name,g,g1,g2,k,n,n2,i1,i2)
print('rule usage',dict(used),'failures',bad)
