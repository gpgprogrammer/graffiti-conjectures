import networkx as nx, math
INF=10**9
def gamma_t_tree(T):
    # DP rooted at 0: state (in S?, has dominating child?)
    root=next(iter(T)); order=list(nx.dfs_preorder_nodes(T,root)); par={root:None}
    for v in order:
        for u in T[v]:
            if u!=par[v]: par[u]=v
    f={}
    for v in reversed(order):
        ch=[u for u in T[v] if u!=par[v]]
        # v in S: children may be in S or not; a child not in S needs domination (from v counts -> any child ok), child in S needs a neighbor in S: v counts.
        # a(child) = min over child's states given parent in S: child's own dominated-ness is satisfied by parent.
        inS_nodom=1; inS_dom_best=INF   # track whether some child in S
        cost_free=0; gain=INF
        for u in ch:
            a_in=min(f[u][(1,0)],f[u][(1,1)])          # u in S, dominated by v (parent in S) -> ok either way
            a_out=min(f[u][(0,0)],f[u][(0,1)])         # u not in S, dominated by parent v
            best=min(a_in,a_out); cost_free+=best; gain=min(gain,a_in-best)
        # (1,1): v in S with some child in S; (1,0): v in S, no child in S (must be dominated by parent)
        A=1+cost_free
        f_v={}
        f_v[(1,1)]=A+gain if ch else INF
        # (1,0): all children not in S
        f_v[(1,0)]=1+sum(min(f[u][(0,0)],f[u][(0,1)]) for u in ch)
        # v not in S: children must be dominated by their own children (parent not in S) -> child states (x,1)
        c2=0; g2=INF
        for u in ch:
            b_in=f[u][(1,1)]; b_out=f[u][(0,1)]; best=min(b_in,b_out); c2+=best; g2=min(g2,b_in-best)
        f_v[(0,1)]=c2+g2 if ch else INF
        f_v[(0,0)]=sum(f[u][(0,1)] for u in ch)
        f[v]=f_v
    r=f[root]; return min(r[(1,1)],r[(0,1)])
def annihilation(G):
    d=sorted(dict(G.degree()).values()); m=sum(d)/2; s=0; k=0
    for x in d:
        if s+x<=m: s+=x; k+=1
        else: break
    return k
def path_cover_tree(T):
    # minimum path cover of a tree = n - max "path forest" edges; greedy DP: each vertex keeps <=2 child edges
    root=next(iter(T)); order=list(nx.dfs_preorder_nodes(T,root)); par={root:None}
    for v in order:
        for u in T[v]:
            if u!=par[v]: par[u]=v
    free={}; edges=0
    for v in reversed(order):
        ch=[u for u in T[v] if u!=par[v]]
        k=sum(1 for u in ch if free[u])
        take=min(k,2); edges+=take; free[v]=(take<2)
    return T.number_of_nodes()-edges
def vertex_cover_tree(T):
    return T.number_of_nodes()-max_indep_tree(T)
def max_indep_tree(T):
    root=next(iter(T)); order=list(nx.dfs_preorder_nodes(T,root)); par={root:None}
    for v in order:
        for u in T[v]:
            if u!=par[v]: par[u]=v
    a={};b={}
    for v in reversed(order):
        ch=[u for u in T[v] if u!=par[v]]
        a[v]=1+sum(b[u] for u in ch); b[v]=sum(max(a[u],b[u]) for u in ch)
    return max(a[root],b[root])
