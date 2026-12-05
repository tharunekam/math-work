"""Extract equal-length same-state loops with distinguishable visible bits."""
import json
import sys
import numpy as np
from probe import CORES, Graph


def witness(k, word):
    g=Graph(k); n=g.n
    x=0
    seen=set()
    while x not in seen:
        seen.add(x)
        for c in word:x=int(g.images[int(c)][0][x])
    base=x
    def backs(target,word):
        mask=np.zeros(n,dtype=bool);mask[target]=True
        out=[mask]
        for c in word[::-1]:
            a,b=g.images[int(c)]
            mask=mask[a]|mask[b]
            out.append(mask)
        return list(reversed(out))
    def path(x,y,w):
        rev=backs(y,w)
        assert rev[0][x]
        env=''
        for i,c in enumerate(w):
            a,b=(int(v[x]) for v in g.images[int(c)])
            if rev[i+1][a]:x=a;env+='0'
            else:assert rev[i+1][b];x=b;env+='1'
        assert x==y
        return env
    for blocks in range(1,18):
        w=word*blocks
        f=g.path(np.array([base]),w)
        if base not in f[-1]:continue
        rev=backs(base,w)
        for t,c in enumerate(w):
            if c=='1':continue
            A=f[t][rev[t][f[t]]]
            zero=A[A%2==0];one=A[A%2==1]
            if len(zero) and len(one):
                x0=int(zero[0]);x1=int(one[0])
                return dict(width=k,wall=word,base=base,ticks=len(w),witness_tick=t,
                    external_words=[path(base,y,w[:t])+path(y,base,w[t:]) for y in [x0,x1]])
    raise RuntimeError('witness not found')


def verify(z):
    # Scalar reference, independent of the vectorized extraction.
    state_mask=(1<<z['width'])-1
    values=[]
    for env in z['external_words']:
        x=z['base']
        for t,e in enumerate(env):
            wall=int(z['wall'][t%len(z['wall'])])
            if t==z['witness_tick']:
                assert not wall
                values.append(x&1)
            neigh=(x>>1)|(int(e)<<(z['width']-1))
            x=(((x<<1)|wall)^(x|neigh))&state_mask
        assert len(env)==z['ticks'] and x==z['base']
    assert z['ticks']%len(z['wall'])==0 and values==[0,1]


if __name__=='__main__':
    k=int(sys.argv[1])
    walls=[CORES[1]+'0'*8,''.join(c+'0'*8 for c in CORES)]
    out=[witness(k,word) for word in walls]
    for z in out:verify(z)
    print(json.dumps(out,indent=2))
