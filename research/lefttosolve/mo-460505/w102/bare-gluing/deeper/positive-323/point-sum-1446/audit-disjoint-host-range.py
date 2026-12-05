"""Find a physical intersection proof on every eliminated incidence-filtered disjoint signed host."""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys


def insist(test,message):
    if not test:
        raise ValueError(message)


def read(p):
    return json.loads(p.read_bytes())


def dump(x):
    return json.dumps(x,separators=(',',':'),sort_keys=True).encode()


def vector(x):
    return [x//3**i%3 for i in reversed(range(7))]


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ('canonical','geometry','fragments','host-census','intervals','output'):
        parser.add_argument('--'+key,type=Path,required=True)
    args=parser.parse_args()
    sys.path.insert(0,str(args.geometry.resolve()))
    import verify_wide as V
    from advance import direct_table,cut_certificate
    add=lru_cache(80000)(V.add);sub=lru_cache(120000)(V.sub)
    rep=lru_cache(None)(V.rep);neg=lru_cache(None)(V.neg)
    def span(x,y):
        a,b=rep(x),rep(y)
        if a==b:return (a,)
        return tuple(sorted((a,b,rep(add(a,b)),rep(sub(a,b)))))
    P=read(args.fragments)
    insist(len(P)==3481 and sha256(json.dumps(P,separators=(',',':')).encode()).hexdigest()=='ea7bab72a8f43ea911f2ffe648392198dfa59a5528cb088d2eb1dd6702e10cad','Wrong physical fragments')
    choices=read(args.host_census)['candidates']['sum_410']['positive']
    permitted={tuple(x) for x in choices}
    constraints=defaultdict(dict)
    for j,(_seed,points,_translation)in enumerate(P):
        for x,y,z in combinations(points,3):
            a,b,c=rep(sub(y,x)),rep(sub(z,x)),rep(sub(z,y))
            key=span(a,b);t=add(x,add(y,z))
            for d in {a,b,c}:
                constraints[key].setdefault((d,t),(j,x,y,z))
    bare=V.source_table(args.canonical,323)
    required=V.line(1446,410)
    for u in required-{rep(410)}:
        for d in [u,neg(u)]:insist(bare.setdefault(d,410)==410,'Wrong initial sum')
    seed=list(map(vector,(0,1446,sub(410,1446))))
    covered=set();total=Counter();proofs=[];survive=[];source={}
    for f in sorted(args.intervals.glob('signs-*.json')):
        r=read(f);lo,hi=r['interval']
        insist(r['sum']==410 and [s['index'] for s in r['results']]==list(range(lo,hi)),'Wrong or incomplete signed interval')
        source[f.name]=sha256(f.read_bytes()).hexdigest()
        for s in r['results']:
            idx=s['index'];orient=tuple(s['orientation']);v,a,sa,sv=orient
            insist(idx not in covered,'Duplicate index');covered.add(idx)
            H=required|{a}
            for g in required:H|=V.line(a,g)
            insist(len(H)==13,'Wrong vector host')
            D=direct_table(bare,seed,{'vertex_a':vector(a),'vertex_v':vector(v),'signs':[sa,sv]})
            if s['status']=='mandatory triangle':
                detail=s['checker_detail']
                insist(cut_certificate(D,[0,detail[0],detail[1]],s['code'])==s['certificate'],'Triangle certificate mismatch')
            witness=None
            for key in sorted({(x,)for x in H}|{span(x,y)for x,y in combinations(sorted(H),2)}):
                for (d,t),(j,x,y,z) in constraints.get(key,{}).items():
                    if D[d]==t:continue
                    insist({rep(sub(y,x)),rep(sub(z,x))}<=H and len({x,y,z})==3,'Triple outside the vector-host coset')
                    insist({x,y,z}<=set(P[j][1]) and t==add(x,add(y,z)) and D[d]!=t,'Wrong nonvector-plane witness')
                    witness={'fragment':j,'coplanar_triple':[x,y,z],'required_local_line_sum':t,'signed_host_sum':D[d],'difference':d,'span':list(key)}
                    break
                if witness:break
            if not witness:
                conflicts=sorted(set(H)&{123,409,1123})
                conflicts=[x for x in conflicts if D[x]==0]
                if conflicts:witness={'independently_forbidden_short_direction':conflicts}
            insist((witness is None)==(orient in permitted),'Independent physical census differs')
            if witness:proofs.append({'index':idx,'orientation':orient,'canonical_status':s['status'],'contradiction':witness})
            if s['status']=='survived'and not witness:survive.append([idx,orient])
            total[(s['status'],bool(witness))]+=1
    result={'sample':323,'direction':1446,'sum':410,'original_vector_host_signs':1120,'signed_range_sha256':source,'checked_signs':len(covered),
            'nonvector_fragment_source':'27d71686a8c7c40ce77423c6799938c838ef7419','unary_source':'ff7573960a7f54fc191e23540d553523f9579f42',
            'cross_classification':[[a,b,n]for(a,b),n in sorted(total.items())],'explicit_exclusion_witnesses':proofs,'remaining_after_both':survive,
            'ambient_completion_proved':False}
    args.output.write_bytes(dump(result)+b'\n')
    print(result['checked_signs'],result['cross_classification'],'remaining',len(survive),flush=True)


if __name__=='__main__':
    main()
