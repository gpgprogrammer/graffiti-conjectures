import numpy as np, subprocess, itertools
def geng(n, flags='-c', res=0, mod=1):
    out = subprocess.run(['geng','-q']+flags.split()+[str(n),f'{res}/{mod}'],capture_output=True).stdout
    return out.split(b'\n')[:-1]
def decode_g6(lines, n):
    N=len(lines); nbits=n*(n-1)//2; nchars=(nbits+5)//6
    raw=np.frombuffer(b''.join(l[1:1+nchars] for l in lines),dtype=np.uint8).reshape(N,nchars)-63
    bits=np.unpackbits(raw[:,:,None],axis=2)[:,:,2:].reshape(N,-1)[:,:nbits]
    A=np.zeros((N,n,n),dtype=np.uint8)
    I,J=zip(*[(i,j) for j in range(n) for i in range(j)])
    A[:,I,J]=bits; A[:,J,I]=bits
    return A, bits
_cache={}
def alpha_batch(bits,n):
    if n not in _cache:
        E=[(i,j) for j in range(n) for i in range(j)]
        S=np.arange(1<<n)
        inside=np.array([((S>>i)&1)&((S>>j)&1) for i,j in E]).T.astype(np.float32)  # (2^n, m)
        pc=np.array([bin(s).count('1') for s in S])
        _cache[n]=(inside,pc)
    inside,pc=_cache[n]
    ind=(bits.astype(np.float32)@inside.T)==0   # N x 2^n
    return (ind*pc).max(1)
