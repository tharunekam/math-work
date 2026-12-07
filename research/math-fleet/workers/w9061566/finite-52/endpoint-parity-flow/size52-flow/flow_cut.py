"""Separate projected sum/difference edge constraints for fractional memberships.

The flow computation chooses a candidate cut. Its validity is purely integral
and depends only on the masks. The integer decoder uses no optimizer.
"""
from collections import Counter
from dataclasses import dataclass

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import breadth_first_order, maximum_flow


@dataclass(frozen=True)
class Cut:
    sum_mask: int
    diff_mask: int
    choices: int


class PairGraph:
    def __init__(self, diameter):
        self.n = int(diameter)
        self.sums = 2*self.n+1
        self.source = self.sums+self.n
        self.sink = self.source+1
        self.a, self.b = np.triu_indices(self.n+1,1)
        self.s = self.a+self.b
        self.h = self.b-self.a
        self.diff_node = self.sums+self.h-1

    def separate(self, x, reps, differences, scale=100_000):
        x, reps, differences = map(np.asarray,(x,reps,differences))
        assert x.shape==(self.n+1,) and reps.shape==(self.sums,) and differences.shape==(self.n+1,)
        if np.any(x < -1e-6) or np.any(x > 1+1e-6):
            raise ValueError("Membership values must lie within the unit box.")
        x = np.clip(x,0.0,1.0)
        lower = np.maximum(0,x[self.a]+x[self.b]-1)
        upper = np.minimum(x[self.a],x[self.b])
        degrees = reps.copy().astype(float)
        degrees[::2] -= x
        degrees /= 2
        sw = degrees - np.bincount(self.s,weights=lower,minlength=self.sums)
        dw = -differences[1:] + np.bincount(self.h-1,weights=lower,minlength=self.n)
        weights = np.concatenate([sw,dw])
        nodes = np.arange(self.source)
        pos = weights>0
        row = np.concatenate([self.s, np.full(pos.sum(),self.source), nodes[~pos]])
        col = np.concatenate([self.diff_node, nodes[pos],np.full((~pos).sum(),self.sink)])
        caps = np.rint(scale*np.concatenate([upper-lower,weights[pos],-weights[~pos]])).astype(np.int64)
        if np.max(caps,initial=0)>=2**31-1:
            raise OverflowError("Reduce the flow discovery scale.")
        graph=coo_matrix((caps,(row,col)),shape=(self.sink+1,self.sink+1)).tocsr()
        graph.eliminate_zeros()
        residual=(graph-maximum_flow(graph,self.source,self.sink).flow).tocsr()
        residual.eliminate_zeros()
        reachable=breadth_first_order(residual,self.source,directed=True,return_predecessors=False)
        inside=np.zeros(self.sink+1,dtype=bool)
        inside[reachable]=True
        isinS,isinH=inside[self.s],inside[self.diff_node]
        outgoing=isinS & ~isinH
        incoming=~isinS & isinH
        choices=(outgoing & (x[self.a]<=x[self.b])) | (incoming & (x[self.a]+x[self.b]>1))
        def mask(bits):
            return int.from_bytes(np.packbits(bits,bitorder="little").tobytes(),"little")
        cut=Cut(mask(inside[:self.sums]),mask(np.r_[False,inside[self.sums:self.source]]),mask(choices))
        rep_coeff,diff_coeff,mem_coeff,rhs=self.decode(cut)
        excess=(sum(v*reps[i] for i,v in rep_coeff.items())+
                sum(v*differences[i] for i,v in diff_coeff.items())+
                sum(v*x[i] for i,v in mem_coeff.items())-rhs)
        return (cut,excess) if excess>1e-6 else (None,0.0)

    def decode(self, cut):
        """Return integer R_s, d_h, x_a coefficient dictionaries and upper RHS."""
        n=self.n
        assert 0<=cut.sum_mask<1<<(2*n+1)
        assert 0<=cut.diff_mask<1<<(n+1) and cut.diff_mask%2==0
        assert 0<=cut.choices<1<<(n*(n+1)//2)
        sum_in=[bool((cut.sum_mask>>s)&1) for s in range(2*n+1)]
        diff_in=[bool((cut.diff_mask>>h)&1) for h in range(n+1)]
        choices=cut.choices.to_bytes((n*(n+1)//2+7)//8,"little")
        r={s:1 for s in range(2*n+1) if sum_in[s]}
        d={h:-2 for h in range(1,n+1) if diff_in[h]}
        x=Counter({a:-1 for a in range(n+1) if sum_in[2*a]})
        rhs=0
        index=0
        for a in range(n+1):
            for b in range(a+1,n+1):
                choice=(choices[index//8]>>(index%8))&1
                index+=1
                sv,dv=sum_in[a+b],diff_in[b-a]
                if sv and not dv: x[a if choice else b]-=2
                elif dv and not sv and choice:
                    x[a]+=2
                    x[b]+=2
                    rhs+=2
        return r,d,{a:v for a,v in x.items() if v},rhs
