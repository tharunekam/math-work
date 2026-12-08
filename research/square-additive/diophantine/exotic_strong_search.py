"""Extend reciprocal-equivalence representatives of same-squareclass strong pairs to exact additive rectangles."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
import hashlib,json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import edge,root,extensions
from transpose_search import rational_square


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--pairs',type=Path,required=True);p.add_argument('--exclude-pairs',type=Path);p.add_argument('--bin',type=Path,required=True)
    p.add_argument('--height',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();pairs=[];ratios=defaultdict(list);head=None
    for l in o.pairs.read_text().splitlines():
        kind,*v=l.split();v=list(map(int,v))
        if kind=='summary':head=v;continue
        D,n1,d1,n2,d2=v;a,b=sorted([F(n1,d1),F(n2,d2)])
        assert a*b<1 and a!=b and all(edge(x,y) for x,y in [(a,a),(b,b),(a,b)]) and rational_square(a/b)
        pairs.append((a,b))
    assert head[-1]==len(set(pairs))==len(pairs)
    if o.exclude_pairs:
        old={tuple(sorted((F(int(v[2]),int(v[3])),F(int(v[4]),int(v[5]))))) for v in
             (line.split() for line in o.exclude_pairs.read_text().splitlines()) if v[0]=='pair'}
        pairs=[ab for ab in pairs if ab not in old]
    for i,(a,b) in enumerate(pairs):
        rho=root(b/a);ratios[rho].append((i,F(1)));ratios[1/rho].append((i,rho))
    keys=sorted(ratios);inp=Path(str(o.out)+'.in');raw=Path(str(o.out)+'.raw')
    inp.write_text(''.join(f'{i} {q.numerator} {q.denominator}\n' for i,q in enumerate(keys)))
    t=time.monotonic()
    with inp.open('rb') as f,raw.open('wb') as log:subprocess.run([o.bin.resolve(),str(o.height)],stdin=f,stdout=log,check=True)
    elapsed=time.monotonic()-t
    xs=[{a,b} for a,b in pairs];blocks=[]
    for l in raw.read_text().splitlines():
        kind,*items=l.split();v=list(map(int,items))
        if kind=='block':blocks.append(v);continue
        k,n,d=v;t=F(n,d);rho=keys[k]
        assert rational_square(1+t*t) and rational_square(1+(t*rho)**2)
        for i,r in ratios[rho]:
            a,b=pairs[i];rootx=t/(a*r);x=a*rootx**2
            assert edge(a,x) and edge(b,x)
            xs[i].add(x)
    output=[];shapes=[];witnesses=[];uniques=set()
    def save(aa,bb,C,tag,i):
        rr=[F(0) if not x else C/x for x in aa];cc=[C*x for x in bb]
        assert len(set(rr))==len(rr) and len(set(cc))==len(cc)
        assert all(rational_square(r+c) for r in rr for c in cc)
        if len(rr)==len(cc)==5:
            fs=certificate(rr,cc);witnesses.append(fs);print('FIVE',json.dumps(fs),flush=True);return
        if len(rr)!=5:rr,cc=cc,rr
        key=tuple(sorted(rr)),tuple(sorted(cc))
        if key not in uniques:
            uniques.add(key);shapes.append(normalize(rr,cc,dict(source='Strong D(1) pair extension',index=i,kind=tag,
                         squareclass=str(C),multiplicative_rows=list(map(str,aa)),multiplicative_columns=list(map(str,bb)))))
    for i,(a,b) in enumerate(pairs):
        extras=sorted(xs[i]-{a,b}); C=a
        graph={z:{v for v in extras if edge(z,v)} for z in extras}
        for l,r in combinations(extras,2):
            common=sorted(graph[l]&graph[r])
            if len(common)>=2:save([0,a,b,l,r],[0,a,b,*common[:2]],C,'same-squareclass',i)
            for t in common:save([0,a,b,l,r],[0,a,b,t],C,'same-squareclass',i)
        # Generate arbitrary nonzero simultaneous extensions of a,b. Check all edges rather than assuming regularity.
        arbitrary={z for z in extensions([a,b]) if z}
        for z in extras:
            arbitrary.update(c for c in extensions([a,b,z]) if c)
        for u,v in combinations(extras,2):
            if edge(u,v):arbitrary.update(c for c in extensions([a,b,u,v]) if c)
        arbitrary-= {a,b}
        triples=defaultdict(set)
        for w in arbitrary:
            assert edge(a,w) and edge(b,w)
            matches=[z for z in extras if edge(z,w)]
            for triple in combinations(matches,3):triples[triple].add(w)
        for trip,common in triples.items():
            tail=sorted(common)
            if len(tail)>=2:save([a,b,*trip],[0,a,b,*tail[:2]],C,'arbitrary fourth extension',i)
            elif tail:save([a,b,*trip],[0,a,b,*tail],C,'arbitrary third extension',i)
        output.append(dict(pair_index=i,pair=[str(a),str(b)],extra_common_squareclass_values=list(map(str,extras)),
                          regular_arbitrary_extensions=len(arbitrary),extra_triples_with_common_extension=len(triples),
                          squareclass_extra_edges=sum(len(v) for v in graph.values()),maximum_extra_degree=max(map(len,graph.values()),default=0)))
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(shapes,indent=2)+'\n')
    rec=dict(parameter_height=o.height,pair_search_summary=head,blocks=blocks,seconds=elapsed,pair_records=output,
             raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest(),rectangles=len(shapes),witnesses=witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(rec,indent=2)+'\n')
    print('pairs',len(pairs),'sum of extra values',sum(len(r['extra_common_squareclass_values']) for r in output),
          'rectangles',len(shapes),'witnesses',len(witnesses))

if __name__=='__main__':main()
