"""Check every displayed index and every residual branch of the two-primary saturation."""
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import gzip,json,sys
from verify_thirds import parameters,add,neg,mul,formal_sum
from third_membership import generated_mod,coordinates
from two_membership import half

def P(v):return tuple(map(Q,v)) if v is not None else None

def all_sums(points,A,B):
    result=[None]
    for T in points:result.extend([add(V,T,A,B) for V in result])
    return result

def divisor_set(abc,basis,tors,reps):
    e,A,B=parameters(abc)
    return [(i,j,add(S,tors[j],A,B)) for i,S in enumerate(all_sums(basis,A,B)) for j in reps]

def no_class(point,k,domain,e,A,B):
    if not k:return False
    for i,j,S in domain:
        v=half(add(point,neg(S),A,B),e,A,B)
        if v is not False and not no_class(v,k-1,domain,e,A,B):return False
    return True

def verify(r):
    abc=tuple(r['abc']);e,A,B=parameters(abc);basis=[P(z) for z in r['initial']]
    for x,y in basis:assert y*y==(x-e[0])*(x-e[1])*(x-e[2])
    tor=list(map(P,r['torsion']));ts=set(tor);reps=r['representatives']
    order2={None,*((Q(z),Q(0)) for z in e)};assert order2<=ts and len(ts)==len(tor)
    assert {add(S,T,A,B) for S in tor for T in tor}==ts
    for T in tor:
        if T is None:continue
        h=half(T,e,A,B)
        if h is not False:assert all(add(h,V,A,B) in ts for V in order2)
    double={add(T,T,A,B) for T in tor}
    cosets=[{add(tor[i],v,A,B) for v in double} for i in reps]
    assert len(reps)==4 and set.union(*cosets)==ts and sum(map(len,cosets))==len(ts)
    idx=1
    if r['extra_torsion']:
        t=r['extra_torsion'];H=P(t['point']);p=t['prime'];old=generated_mod(p,abc,basis)
        assert len(ts)==8 and H in ts and H not in order2 and len(old)==t['subgroup_size'] and coordinates(p,H) not in old
        idx*=2
    else:assert ts==order2
    exact_steps=0
    for step in r['steps']:
        H=P(step['half']);T=P(step['torsion']);k=step['replaced_index'];mask=step['mask'];v=[mask>>i&1 for i in range(len(basis))]
        assert T in ts and v[k]==1 and add(H,H,A,B)==add(formal_sum(v,basis,A,B),T,A,B)
        if 'prime' in step:
            p=step['prime'];old=generated_mod(p,abc,basis+[T for T in tor if T]);assert old is not None
            assert len(old)==step['image_size'] and coordinates(p,H) not in old
        else:
            assert no_class(H,step['descent_depth'],divisor_set(abc,basis,tor,reps),e,A,B);exact_steps+=1
        basis[k]=H;idx*=2
    assert idx==r['index']
    cert={(mask,j):(P(raw),word,t) for mask,j,raw,word,t in r['final_words']};assert len(cert)==len(r['final_words'])
    hits=0
    for mask,j,S in divisor_set(abc,basis,tor,reps):
        if mask==0:continue
        key=(mask,j);H=half(S,e,A,B)
        if H is False:assert key not in cert;continue
        hits+=1;V,word,t=cert[key]
        if S is None:assert V is None;continue
        assert V==H and word is not None and len(word)==len(basis) and 0<=t<len(tor)
        W=add(formal_sum(word,basis,A,B),tor[t],A,B)
        assert V==W or V==neg(W)
    assert hits==len(cert)
    return idx,(2**len(basis)-1)*len(reps),hits,exact_steps

def main():
    for label in sys.argv[1:] or ['orig','ray']:
        stats=Counter();idx=Counter()
        files=sorted(Path('.').glob('two-'+label+'-part-*.jsonl.gz')) or [Path('two-'+label+'-certificates.jsonl.gz')]
        for source in files:
            with gzip.open(source,'rt') as stream: rows=[json.loads(s) for s in stream]
            for r in rows:
                i,total,hits,tree=verify(r);idx[i]+=1;stats['tested_residue_classes']+=total
                stats['rational_halves_or_zero']+=hits;stats['exact_descent_steps']+=tree
        result={'models':sum(idx.values()),'saturation_index':dict(idx),**stats}
        Path('two-'+label+'-verified.json').write_text(json.dumps(result,indent=2)+'\n');print(label,result,flush=True)
if __name__=='__main__':main()
