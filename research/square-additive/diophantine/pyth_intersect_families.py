"""Check common Pythagorean directions of multiple independently expanded rational multipliers."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import root
from pyth_multiplier_search import expand
from transpose_search import rational_square

def mesh(groups):
    by=defaultdict(list)
    for m,pts in groups.items():
        for t in pts:by[t].append(m)
    common=defaultdict(list)
    for t,ms in by.items():
        for pair in combinations(sorted(ms),2):common[pair].append(t)
    return common

def rectangle(scales,points,source):
    s=[F(1),*scales];p=list(points);rs=[F(0),*[1/(v*v) for v in s]];cs=[F(0),*[v*v for v in p]]
    assert len(set(rs))==len(rs) and len(set(cs))==len(cs)
    assert all(rational_square(r+c) for r in rs for c in cs)
    if len(rs)==len(cs)==5:return 'five',certificate(rs,cs)
    if len(cs)==4:cs,rs=rs,cs
    assert len(cs)==5 and len(rs)==4
    return 'near',normalize(cs,rs,dict(source=source,scale_ratios=list(map(str,s)),common_points=list(map(str,p))))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ['engine','charts','out']:p.add_argument('--'+arg,type=Path,required=True)
    for arg,default in [('multiplier-height',100),('pyth-height',4000),('seed-height',20000),('bits',1200),('basis',21),('multiples',12)]:p.add_argument('--'+arg,default=default,type=int)
    a=p.parse_args();t0=time.monotonic();base={F(i,j) for i in range(2,a.multiplier_height+1) for j in range(1,i) if math.gcd(i,j)==1}
    initial=defaultdict(set);charts=json.loads(a.charts.read_bytes())['charts'];expected=[]
    for ch in charts:
        L=list(map(F,ch['five_legs']))[1:];R=list(map(F,ch['four_legs']))[1:]
        for left,right in [(L,R),(R,L)]:
            for pivot in right:
                factors=[pivot/v for v in right if v!=pivot];sample=[l/pivot for l in left]
                expected.append((factors,sample))
                for m in factors:
                    for s in sample:
                        if m>1:initial[m].add(s)
                        else:initial[1/m].add(m*s)
    batches=[(sorted(base),a.pyth_height),(sorted(set(initial)-base),a.seed_height)]
    source=[];modchecks=0
    for ms,H in batches:
        if not ms:continue
        req=''.join(f'{i} {m.numerator} {m.denominator}\n' for i,m in enumerate(ms))
        run=subprocess.run([a.engine.resolve(),str(H)],input=req,text=True,check=True,capture_output=True)
        counts=[]
        for line in run.stdout.splitlines():
            kind,*v=line.split();v=list(map(int,v))
            if kind=='block':counts.append(v);continue
            i,n,d=v;m=ms[i];t=F(n,d)
            assert rational_square(1+t*t) and rational_square(1+(m*t)**2);modchecks+=1
            initial[m].add(t)
        source.append(dict(multiplier_count=len(ms),euclid_height=H,input_sha256=sha256(req.encode()).hexdigest(),output_sha256=sha256(run.stdout.encode()).hexdigest(),blocks=counts))
    before=time.monotonic()-t0;groups={};info=[]
    for m,raw in sorted(initial.items()):
        pts=raw|{1/(m*t) for t in raw}
        if len(pts)<4:continue
        vals,basis=expand(m,pts,a.bits,3,a.multiples,a.basis)
        for t in vals:assert rational_square(1+t*t) and rational_square(1+(m*t)**2)
        groups[m]=set(vals);groups[1/m]={m*t for t in vals}
        info.append(dict(m=str(m),raw=len(raw),points=len(vals),basis=basis,sha256=sha256(('\n'.join(map(str,vals))+'\n').encode()).hexdigest()))
    pairs=mesh(groups);stats=Counter(map(len,pairs.values()));candidates=defaultdict(set)
    # Each triple of directions with three compatible nonidentity multipliers gives the transpose of a near grid.
    # Four common directions for a pair give a near grid. The exact group intersections promote it to a fifth.
    near=[];five=[];seen=set();triples=defaultdict(set)
    for (m,n),pts in pairs.items():
        if len(pts)<3:continue
        for triple in combinations(sorted(pts),3):
            triples[triple].update([m,n])
        for quartet in combinations(sorted(pts),4):candidates[quartet].update([m,n])
    def accept(scales,points):
        k=tuple(sorted(scales)),tuple(sorted(points))
        if k in seen:return
        seen.add(k);tag,cert=rectangle(k[0],k[1],'Pythagorean multiplier intersections')
        if tag=='five':five.append(cert);print('FIVE',json.dumps(cert),flush=True)
        else:near.append(cert)
    for pts,scales in candidates.items():
        ss=sorted(scales)
        for pair in combinations(ss,2):accept(pair,pts)
        if len(ss)>=3:accept(ss[:3],pts)
    for pts,scales in triples.items():
        for trip in combinations(sorted(scales),3):accept(trip,pts)
    for scales,pts in expected:
        for m in scales:assert all(t in groups[m] for t in pts)
    # Each row/column pivot of every supplied rectangle appears in the implication above.
    out=dict(inputs=source,verified_source_points=modchecks,direct_seconds=before,elapsed_seconds=time.monotonic()-t0,initialization_charts=len(charts),
             expected_pivots=len(expected),bases=info,signed_multiplier_count=len(groups),pair_intersection_histogram=dict(sorted(stats.items())),near=len(near),full=five)
    Path(str(a.out)+'.seeds.json').write_text(json.dumps(near,indent=2)+'\n');Path(str(a.out)+'.json').write_text(json.dumps(out,indent=2)+'\n')
    print('groups',len(groups),'positive pairs',dict(stats),'near',len(near),'full',len(five),flush=True)
if __name__=='__main__':main()
