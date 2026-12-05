"""Prune superfluous dual rows using exact integers at each leaf."""
from pathlib import Path
from bench import prepare
import json, sys
from collections import Counter

def thin(source, n, bound, bank):
    rows=prepare(n,bank)
    stats=Counter()
    def slimmer(node,yes,no):
        if node[0]=='s':
            return ['s',node[1],slimmer(node[2],yes|1<<node[1],no),slimmer(node[3],yes,no|1<<node[1])]
        if node[0]=='c':
            stats['old']+=1;stats['new']+=1
            return node
        denom=node[1]
        prices=node[2]
        original=1 if node[0]=='c' else len(prices)
        stats['old']+=original
        holes=n-bound-no.bit_count()
        if holes<=0:return ['l',1,[]]
        free=((1<<n)-1)^yes^no
        candidates=[]
        for ix,(mask,w,q,_,_) in enumerate(rows):
            res=mask&free
            quota=q-(mask&no).bit_count()
            if quota>res.bit_count():
                stats['new']+=1
                return ['c',ix]
            if quota>=holes:
                stats['new']+=1
                return ['l',1,[[ix,1]]]
            if quota>0:candidates.append((res,quota,ix))
        best=prices
        best_d=denom
        for order in [lambda z:z[0].bit_count()/z[1],lambda z:(-z[1],z[0].bit_count())]:
            candidates.sort(key=order)
            used=total=0;sel=[]
            for res,quota,ix in candidates:
                if used&res:continue
                used|=res;total+=quota;sel.append((ix,1))
                if total>=holes:
                    if len(sel)<len(best):best,best_d=sel,1
                    break
        # A row that contributes no unique slack can be deleted outright.
        coeff=[0]*n
        cap_cost=0
        for ix,price in best:
            mask,w,q,_,_=rows[ix]
            cap_cost+=price*(w-q)
            for i in range(n):
                if mask>>i&1:coeff[i]+=price
        def excess(co, cap):
            return cap + sum(max(0,best_d-x) for i,x in enumerate(co) if not no>>i&1) - sum(max(0,x-best_d) for i,x in enumerate(co) if yes>>i&1) - (bound+1)*best_d
        assert excess(coeff,cap_cost)<0
        keep=[]
        for ix,price in sorted(best,key=lambda priced:priced[1]):
            mask,w,q,_,_=rows[ix]
            nc=cap_cost-price*(w-q)
            vals=[v-price*(mask>>i&1) for i,v in enumerate(coeff)]
            if excess(vals,nc)<0:coeff=vals;cap_cost=nc
            else:keep.append((ix,price))
        stats['new']+=len(keep)
        return ['l',best_d,keep]
    tree=slimmer(json.loads(source.read_text()),0,0)
    target=source.with_name('thin-'+source.name)
    target.write_text(json.dumps(tree,separators=(',',':')))
    print(source.name,dict(stats),target.stat().st_size,flush=True)

if __name__=='__main__':
    here=Path(__file__).parent
    thin(here/sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4])
