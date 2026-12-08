"""Merge four-hit extensions, deconflict transposes and retain a small integer gap for direct fifth searches."""
import argparse
import hashlib
import json
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,lcm
from pathlib import Path

from asymmetric_report import certificate
from catalog_external_seeds import normalize
from known_affine_grids import registry
from transpose_search import rational_square


def add(reg,seed,source):
    marks,roots,_=seed
    return reg.add(tuple(sorted(roots)),[F(y)**2-roots[0]**2 for y in marks],source,1)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seeds',type=Path,nargs=2,required=True)
    cli.add_argument('--known',type=Path,nargs='+',required=True)
    m=cli.add_mutually_exclusive_group(required=True)
    m.add_argument('--cycles',type=Path,nargs=2)
    m.add_argument('--cycle-index',type=Path)
    cli.add_argument('--generators',type=Path,required=True)
    cli.add_argument('--halves',type=Path)
    cli.add_argument('--additional',type=Path,nargs='*',default=[])
    cli.add_argument('--out',type=Path,required=True)
    args=cli.parse_args()
    r=registry()
    for f in [*args.known,*args.seeds]:
        for i,s in enumerate(json.loads(f.read_bytes())):add(r,s,dict(input=f.name,index=i))
    base=len(r.grids)
    seeds=[json.loads(f.read_bytes()) for f in args.seeds]
    shas=[hashlib.sha256(f.read_bytes()).hexdigest() for f in args.seeds]
    extras=defaultdict(lambda:defaultdict(set)); witnesses=[]
    def record(band,number,t,hits,source):
        meta=seeds[band][number][2]
        labels=list(map(F,meta['original_five_labels']))
        actual=tuple(sorted(x for x in labels if rational_square(x+t)))
        assert tuple(sorted(hits))==actual and t not in set(map(F,meta['original_four_offsets']))
        if len(actual)==5:
            witnesses.append(certificate(actual,[*map(F,meta['original_four_offsets']),t]))
            print('FIVE',witnesses[-1],flush=True)
        else:
            assert len(actual)==4
            extras[band,number,actual][t].add(source)
    completed=[]
    if args.cycle_index:
        indexed=json.loads(args.cycle_index.read_bytes())['campaigns']
    else:
        indexed=[[json.loads(f.read_bytes()) for f in sorted(folder.glob('*.json'))] for folder in args.cycles]
    for band,(campaign,table) in enumerate(zip(indexed,seeds,strict=True)):
        done=set()
        for data in campaign:
            idx=data['table']-1
            assert data['seeds_sha256']==shas[band] and idx not in done
            done.add(idx)
            marks,roots,meta=table[idx]
            scale=F(*meta['square_scale']);anchor=F(meta['anchor'])
            labels=list(map(F,meta['original_five_labels']))
            assert all(roots[i]**2==scale*(v+anchor) for i,v in enumerate(labels))
            for n,d,ii in data['additional_rows']:
                record(band,idx,F(n,d)/scale+anchor,[labels[i] for i in ii],'cycle')
        completed.append(len(done))
    gens=json.loads(args.generators.read_bytes());assert gens['source_sha256']==shas[1]
    for v in gens['extra_four_column_rows']:
        record(1,v['seed'],F(v['original_offset']),list(map(F,v['matching_original_labels'])),'three-column')
    for v in gens['extra_five_column_rows']:
        record(1,v['seed'],F(v['original_offset']),list(map(F,v['matching_original_labels'])),'three-column')
    if args.halves:
        halves=json.loads(args.halves.read_bytes());assert halves['source_sha256']==shas[1]
        for v in halves['direct_extra_four']+halves['direct_extra_five']:
            record(1,v['seed'],F(v['original_offset']),list(map(F,v['matching_original_labels'])),'halves')
    for path in args.additional:
        data=json.loads(path.read_bytes())
        for v in data['four_hits']:
            record(v['band'],v['seed'],F(v['original_offset']),list(map(F,v['matching_original_labels'])),'direct-four')
    results=[]; fresh=[]; charts=defaultdict(set); chart_ids=defaultdict(set); counter=Counter()
    for (band,number,hits),values in sorted(extras.items()):
        meta=seeds[band][number][2]
        old=set(map(F,meta['original_four_offsets']))
        for y,ss in values.items():counter['+'.join(sorted(ss))]+=1
        for new_five in combinations(sorted(old|set(values)),5):
            src=dict(input_sha256=shas[band],seed_zero_based=number,matched_four=list(map(str,hits)),
                     original_new_rows={str(y):sorted(ss) for y,ss in values.items()})
            new=normalize(new_five,hits,dict(source='Transpose of mixed-core fourth hits',**src))
            gid=add(r,new,src)
            if gid==base+len(fresh):fresh.append(new)
            results.append(dict(band=band,seed=number,rows=list(map(str,new_five)),hits=list(map(str,hits)),grid=gid))
            # Keep every coordinate chart on each new marked shape: different gap charts can see different q.
            if gid<base:continue
            best=None
            for a,b in combinations(new_five,2):
                gap=b-a
                # A common square scale makes the translated anchor gap integral.
                fac=gap.denominator
                for p in [isqrt(fac)]:
                    if p*p==fac:fac=p
                scale=fac*fac;D=gap*scale
                assert D.denominator==1
                ss=tuple(sorted((x-a)*scale for x in new_five if x not in (a,b)))
                if not all(isqrt(s.denominator)**2==s.denominator for s in ss):continue
                zz=tuple(sorted((y+a)*scale for y in hits))
                if not all(rational_square(z) for z in zz):continue
                score=(int(D),max(s.denominator for s in ss),max(abs(s.numerator) for s in ss))
                if best is None or score<best[0]:best=score,(int(D),ss),zz
            assert best is not None
            _,key,zz=best
            charts[key].update(zz);chart_ids[key].add(gid)
    seeds_out=Path(str(args.out)+'.seeds.json');seeds_out.write_text(json.dumps(fresh,indent=2)+'\n')
    cases=[];native=[]
    for (D,ss),zz in sorted(charts.items()):
        if len(zz)>4:
            proof=certificate([0,D,*ss],sorted(zz)[:5]);witnesses.append(proof); print('FIVE',proof,flush=True)
        assert len(zz)>=4
        idx=len(cases)
        cases.append([D,[str(s) for s in ss],sorted(map(str,zz))])
        vals=[str(v) for s in ss for v in (s.numerator,isqrt(s.denominator))]
        native.append(' '.join([str(idx),str(D),*vals]))
    Path(str(args.out)+'.in').write_text('\n'.join(native)+'\n')
    Path(str(args.out)+'.charts.json').write_text(json.dumps(cases,separators=(',',':'))+'\n')
    out=dict(source_sha256=shas,cycle_tables=completed,base_count=base,distinct_four_hits=sum(counter.values()),
             source_contributions=dict(counter),fresh_shapes=len(fresh),direct_charts=len(cases),
             results=results,witnesses=witnesses+r.witnesses)
    Path(str(args.out)+'.receipt.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ['results','witnesses']},'witnesses',len(out['witnesses']))
    if cases:print('maximum D, |s.num|, sqrt(s.den)',max(c[0] for c in cases),
          max(abs(F(s).numerator) for c in cases for s in c[1]),max(isqrt(F(s).denominator) for c in cases for s in c[1]))


if __name__=='__main__':main()
