"""Replay the whole witness using only the Lean literals and proper divisions."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import json
from math import gcd, prod
from pathlib import Path
import re


HERE=Path(__file__).resolve().parent
OUT=HERE/'compact'
SELECTOR=HERE/'review/CompactCompositeDivisors.lean.inc'
SOURCE=OUT/'ChargeWitnessData.lean.inc'


def arrays(source):
    return {name:[int(x.strip(),0) for x in body.split(',') if x.strip()]
            for name,body in re.findall(r'private def (\w+) : Array Nat := #\[([^\]]*)\]',source,re.S)}


def main(source, selector, report_dir):
    if not __debug__:
        raise RuntimeError('Run in ordinary Python mode so all verification assertions execute')
    # These two exact Lean includes are the only files this verifier reads.
    witness_source=source.read_bytes()
    assert sha256(witness_source).hexdigest()=='765ed53c32e627734fae992d4b1bced3b1e71baf64afaf5e52a33af234603b6f'
    data=arrays(witness_source.decode())
    divisor_source=selector.read_bytes()
    assert sha256(divisor_source).hexdigest()=='ab58cc35b698812d33d5f7615ffbbd85d0a44d1baa948dff12ceed89c5202501'
    divs=arrays(divisor_source.decode())
    table,tape=data['zTable'],data['tape']
    offsets,indices,pool=(divs[name] for name in ('compositeOffsetData','compositeIndexData','compositeFactorPool'))
    counts=Counter()
    lean_counts=Counter()
    composite_queries=set()

    def bits(pos,w):
        i,j=divmod(pos,240)
        remaining=240-j
        a=tape[i]>>j
        if w<=remaining: return a%(1<<w)
        return a+((tape[i+1]%(1<<(w-remaining)))<<remaining)

    def word(xs,i,width,per):
        return (xs[i//per]>>(i%per*width))%(1<<width)

    @lru_cache(None)
    def excluded(q):
        g=gcd(q,200560490130)
        if 1<g<q: d=g
        else:
            bucket=(q+(q>>17))%1181
            shift=word(offsets,bucket,7,34)
            slot=(q+(q>>11)+(q>>37)+shift)%6373
            d=pool[word(indices,slot,11,21)]
        return 1<d<q and q%d==0

    def reject(q,kind):
        assert excluded(q), (kind,q)
        composite_queries.add(q)
        counts[kind]+=1

    roots=[]
    digest=sha256()
    samples={}

    def visit(l,b,D,X,start):
        assert l>0 and b==max(X) and X==sorted(set(X)) and all(f>1 for f in X)
        twoK=6*prod(X)
        assert D<twoK
        t=twoK<<100
        s=((twoK-D)<<100)-twoK
        assert s>0
        H=max(8192,b+1,(64*len(X)*t+s-1)//s)
        tag=bits(start,11)
        z=b+1 if tag==0 else H if tag==1 else table[tag-2]
        e=next((e for e in (7,13,17,19,31) if z<=(1<<e)-1),61)
        first=max(2097153,min(H,6*z-1))
        second=3*((1<<e)-2)
        B=s*first*second-t*(second+8*first)
        C=t*first*second
        r=bits(start+11,5)
        a=[bits(start+16+i*r,r) for i in range(len(X))]
        pos=start+16+len(X)*r
        threshold=2*C*(1<<r)
        assert e>=2 and H>=2 and b+1<=z<=H and B>0 and C>0
        assert sum(a)<1<<r and all((H-1)*B*v>=threshold for v in a)
        assert all(k>=e or (1<<k)-1<z for k in (2,3,5,7,13,17,19,31))
        assert (Fraction(1,first)+Fraction(8,second)+Fraction(B*sum(a),C<<r) <
                1-Fraction(D,twoK)-Fraction(1,1<<100))
        for k in range(e):
            q=(1<<k)-1
            if q>=z and q not in (23,137,547): reject(q,'mersenne')
        candidates=[(0,1,0)]
        for i,(f,v) in enumerate(zip(X,a)):
            candidates+= [(mask+(1<<i),m*f,c+v) for mask,m,c in candidates if 2*m*f-1<=H]
        children=[]
        for mask,m,cost in candidates:
            q=6*m-1
            if b<q<=H and q%2097152==1: reject(q,'modulus')
            k,y=1,2*m-1
            while y<=H:
                if y>=z:
                    if not mask or (y-1)*B*cost>=threshold: break
                    reject(y,'charge')
                elif y>b and y not in (23,137,547):
                    nextX=[f for i,f in enumerate(X) if not mask & (1<<i)] + [y]
                    nextD=D<<k
                    if nextD>=6*prod(nextX):
                        assert l>1
                        counts['direct_or_composite']+=1
                    elif excluded(y):
                        reject(y,'successor')
                    else:
                        children.append((l-1,y,nextD,nextX))
                k+=1
                y=2*y+1
        # Independent operational comparison against the specific Lean executor:
        # its pay scan may accept the charge before reaching z. Its separate
        # child scan tries the proper divisor before creating the next state.
        lean_children=[]
        for mask,m,cost in candidates:
            lean_counts['local_subsets']+=1
            if mask:
                for k in range(1,(H+1).bit_length()):
                    y=(m<<k)-1
                    lean_counts['pay_scan_iterations']+=1
                    if y>H or (2<=y and (y-1)*B*cost>=threshold): break
                    if y>=z:
                        assert excluded(y)
                        lean_counts['pay_composite']+=1
            if 2*m-1>z: continue
            lean_counts['child_subsets']+=1
            for k in range(1,(z+1).bit_length()):
                y=(m<<k)-1
                lean_counts['child_scan_iterations']+=1
                if y>=z: break
                if y<=b or y in (23,137,547): continue
                if excluded(y):
                    lean_counts['child_composite_before_state']+=1
                    continue
                ys=[f for i,f in enumerate(X) if not mask & (1<<i)]+[y]
                nextD=D<<k
                assert l>1
                if nextD>=6*prod(ys):
                    lean_counts['recursive_direct']+=1
                else:
                    lean_children.append((l-1,y,nextD,ys))
        assert children==lean_children
        digest.update(json.dumps([start,pos,l,b,D,X,z,H,e,r,a],separators=(',',':')).encode()+b'\n')
        counts['rows']+=1
        subtree=1
        for child in children:
            pos,size=visit(*child,pos)
            subtree+=size
        roots.append((subtree,start,pos,l,b,D,X))
        for size in (1,8,32,128,512,2048):
            if size<=subtree<2*size:
                prior=samples.get(size)
                if prior is None or subtree<prior[0]: samples[size]=(subtree,start,pos,l,b,D,X)
        return pos,subtree

    end,size=visit(46,43,8388608,[5,13,17,31,43],0)
    assert end==978910 and size==20960 and len(roots)==size
    rejected_bytes=(json.dumps(sorted(composite_queries),separators=(',',':'))+'\n').encode()
    assert sha256(rejected_bytes).hexdigest()=='25cb8fa4fc9a5a27b1e25dbbaa55e905364dcd33d43f67c552403132f6bee765'
    report={'positive_root':[46,43,0,8388608,[5,13,17,31,43]],'uses_primality_oracle':False,
            'all_missing_children_proved_composite_by_proper_divisor':True,
            'positive_rows':size,'consumed_bits':end,'counts':dict(counts),
            'distinct_rejected':len(composite_queries),'all_queried_including_live':excluded.cache_info().currsize,
            'traversal_sha256':digest.hexdigest(),'lean_witness_data_bytes':len(witness_source),
            'lean_witness_data_sha256':sha256(witness_source).hexdigest(),
            'lean_divisor_selector_bytes':len(divisor_source),'lean_divisor_selector_sha256':sha256(divisor_source).hexdigest(),
            'calibration_samples_fields':['subtree_charge_rows','initial_bit','final_bit','l','b','D','X'],
            'calibration_samples':samples,'kernel_checked':False}
    report_dir.mkdir(parents=True,exist_ok=True)
    (report_dir/'FINAL-NATIVE-REPLAY.json').write_text(json.dumps(report,indent=2)+'\n')
    operational={'positive_rows':size,'consumed_bits':end,'identical_order_of_nondirect_children_at_every_state':True,
                 'generic_mersenne_cut_verified_for_every_row':True,'exact_aggregate_rational_guards_for_every_row':True,
                 'pure_proper_divisors_only':True,'counts':dict(lean_counts),'traversal_sha256':digest.hexdigest(),
                 'kernel_checked':False}
    (report_dir/'EXECUTABLE-REPLAY.json').write_text(json.dumps(operational,indent=2)+'\n')
    print(json.dumps(report,separators=(',',':')))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data',type=Path,default=SOURCE)
    parser.add_argument('--divisors',type=Path,default=SELECTOR)
    parser.add_argument('--report-dir',type=Path,default=OUT)
    args=parser.parse_args()
    main(args.data,args.divisors,args.report_dir)
