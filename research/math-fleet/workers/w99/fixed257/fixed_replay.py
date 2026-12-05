"""Reproduce finite branches of W43's exact SevenFixedStrong numerical checker.
The search is untrusted until Lean replays its certificates. Base model and
primality screens from W43's credited adaptation of @nocluetoday PR 52334.
"""
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json
from math import prod
import sys
import time
import zlib

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE / 'generator'))
from sharp_model_base import Search
from quantized_cutoff_exact import round_cutoff

class Fixed(Search):
    def __init__(self):
        super().__init__('fermat257',0,(BASE/'generator/SevenArith.snapshot.lean').read_text(),fermat=True)
    def state(self,X,N):
        params=self.params(X)
        S,Z,O,c=params
        lo=hi=max(5,N)
        while not self.rough(params,hi):
            hi *= 2
        top=16*round_cutoff(N,hi,8)
        entries=[]
        for p in self.range_candidates(X,O,S,N,top):
            if self.skip(p,X,S,Z):continue
            entries.append((p,tuple(i for i,q in enumerate(O) if (p+1)%q==0), (p+1)%3==0))
        primes=[v[0] for v in entries]
        def guard(L):
            V=16*L
            a=[V]*len(O);h=t=V
            for p,indices,charged in entries[bisect_left(primes,L):bisect_left(primes,V)]:
                if indices:
                    for i in indices:a[i]=min(a[i],p)
                elif charged:h=min(h,p)
                else:t=min(t,p)
            return ((self.pow256+1)*2188*S*prod(w+1 for w in a)*(2*(h+1))**c*3*(t+1)
                    < 2*self.pow256*2187*Z*prod(w-1 for w in a)*(2*h-1)**c*(3*t-5))
        while lo<hi and round_cutoff(N,lo,8)!=round_cutoff(N,hi,8):
            mid=(lo+hi)//2
            if guard(mid):hi=mid
            else:lo=mid+1
        U=round_cutoff(N,lo,8)
        assert guard(U)
        return U,primes[:bisect_left(primes,U)]
    def walk(self,X,N,limit):
        if self.nodes>=limit:raise OverflowError
        self.nodes+=1
        U,kids=self.state(X,N)
        return [U,16*U,[[p,self.walk([p]+X,p+1,limit)] for p in kids]]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('limit',type=int)
    parser.add_argument('--prefix',type=int,nargs='*',default=[])
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    X=[11,43,257,23,137,547];N=3
    model=Fixed()
    for p in args.prefix:
        U,kids=model.state(X,N)
        assert p in kids
        N=p+1;X=[p]+X
    U,kids=model.state(X,N)
    print('prefix',args.prefix,'cutoff',U,'children',kids,flush=True)
    table=[]
    for p in reversed(kids):
        model.nodes=0;start=time.monotonic()
        path=args.out/('subtree-'+'-'.join(map(str,[*args.prefix,p]))+'.json.z')
        if path.exists():
            table.append({'first':p,'status':'previous','sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
            continue
        item={'first':p}
        try:
            cert=model.walk([p]+X,p+1,args.limit)
            raw=json.dumps(cert,separators=(',',':')).encode()
            path.write_bytes(zlib.compress(raw,9))
            item.update(status='complete_numerical',sha256=hashlib.sha256(path.read_bytes()).hexdigest(),uncompressed_bytes=len(raw))
        except OverflowError:item.update(status='incomplete')
        item.update(nodes=model.nodes,seconds=round(time.monotonic()-start,3))
        print(item,flush=True);table.append(item)
        (args.out/('branches-'+'-'.join(map(str,args.prefix))+'.json')).write_text(json.dumps(dict(prefix=args.prefix,root_X=X,root_N=N,U=U,V=16*U,children=kids,inspected=table,lean_verified=False),indent=2)+'\n')

if __name__=='__main__': main()
