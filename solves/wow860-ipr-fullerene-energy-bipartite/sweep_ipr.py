import subprocess, sys, math, numpy as np, networkx as nx
n0,n1,r,mod=map(int,sys.argv[1:5])
for n in range(n0,n1+1,2):
    out=subprocess.run(['buckygen','-d','-I','-g',f'{n}d',f'{r}/{mod}'],capture_output=True).stdout.split()
    bound=n-math.isqrt(12*n//5)-1     # floor(sqrt(12n/5)) via isqrt of floor(12n/5) (<= true floor)
    # careful: isqrt(floor(12n/5)) == floor(sqrt(12n/5)) since sqrt is monotone and floor(sqrt(floor(x)))=floor(sqrt(x))
    worst=-1e9; bad=[]
    for l in out:
        A=nx.to_numpy_array(nx.from_graph6_bytes(l)); ev=np.linalg.eigvalsh(A); sp=ev[ev>0].sum()
        g=sp-bound
        if g>worst: worst=g
        if g>-1e-6: bad.append(l.decode())
    print(n,r,'IPR',len(out),'max(sumpos - (n-floor(sqrt(12n/5))-1))',round(worst,4) if out else None,'NEEDS_EXACT_b:'+str(len(bad)) if bad else '',flush=True)
    if bad: open(f'needb_{n}_{r}.txt','w').write('\n'.join(bad))
