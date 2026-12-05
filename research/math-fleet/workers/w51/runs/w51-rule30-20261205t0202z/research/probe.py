"""Nondeterministic finite eastern strips. Low bit is the cell next to the wall."""
import numpy as np

CORES = ("10011", "11011")


class Graph:
    def __init__(self, width):
        self.width = width
        self.n = 1 << width
        x = np.arange(self.n, dtype=np.int32)
        self.images = []
        for c in range(2):
            y = ((x << 1 | c) ^ (x | x >> 1)) & (self.n - 1)
            z = ((x << 1 | c) ^ (x | x >> 1 | self.n >> 1)) & (self.n - 1)
            self.images.append((y,z))

    def image(self, S, c):
        a,b=self.images[int(c)]
        out=np.zeros(self.n, dtype=bool)
        out[a[S]]=True
        out[b[S]]=True
        return np.flatnonzero(out)

    def path(self,S,w):
        seq=[S]
        for c in w: seq.append(self.image(seq[-1],c))
        return seq

    def white_closure(self,S):
        while True:
            nxt=np.union1d(S,self.image(S,0))
            if len(nxt)==len(S): return S
            S=nxt

    def envelope(self, words, variable):
        S=np.arange(self.n, dtype=np.int32)
        hist=[len(S)]
        for _ in range(100):
            nxt=np.unique(np.concatenate([self.path(S,w)[-1] for w in words]))
            if variable: nxt=self.white_closure(nxt)
            hist.append(len(nxt))
            if np.array_equal(nxt,S): return S,hist
            S=nxt
        raise RuntimeError('transient >100 blocks')

    def bad(self,S,w):
        return [k for k,(c,p) in enumerate(zip(w,self.path(S,w))) if c=='0' and
                np.any(p%2==0) and np.any(p%2==1)]


if __name__ == '__main__':
    import argparse
    par=argparse.ArgumentParser()
    par.add_argument('lo',type=int);par.add_argument('hi',type=int)
    op=par.parse_args()
    words=tuple(c+'0'*8 for c in CORES)
    for k in range(op.lo,op.hi+1):
        g=Graph(k)
        for v in (False, True):
            s,h=g.envelope(words,v)
            print(k,'vary' if v else 'fix',h,[g.bad(s,w) for w in words],flush=True)
