"""Merge independent 4-of-5 observations across affine-square charts, then seek new fifth columns."""
import argparse
import json
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from known_affine_grids import registry
from transpose_search import rational_square


def load(p):
    return json.loads(p.read_text())


def register(reg,row,meta):
    marks,roots,_=row
    return reg.add(tuple(sorted(roots)),[F(x)**2-roots[0]**2 for x in marks],meta,1)


def best_chart(labels,opposites):
    choices=[]
    for a,b in combinations(sorted(labels),2):
        delta=b-a
        den=delta.denominator
        # This scale always clears the gap; a square denominator admits its smaller square root.
        if isqrt(den)**2==den:den=isqrt(den)
        sc=den*den;D=delta*sc
        extras=tuple(sorted((x-a)*sc for x in labels if x!=a and x!=b))
        zz=tuple(sorted((x+a)*sc for x in opposites))
        if any(isqrt(x.denominator)**2!=x.denominator for x in extras):continue
        assert D.denominator==1 and all(rational_square(z) for z in zz)
        cost=(int(D),max(x.denominator for x in extras),max(abs(x.numerator) for x in extras))
        choices.append((cost,(int(D),extras),zz))
    return min(choices) if choices else None


def main():
    c=argparse.ArgumentParser(description=__doc__)
    c.add_argument('--known',type=Path,nargs='+',required=True)
    c.add_argument('--old-seeds',type=Path,nargs=2,required=True)
    c.add_argument('--old-frontier',type=Path,required=True)
    c.add_argument('--extra-observations',type=Path,nargs='*',default=[])
    c.add_argument('--scan',nargs=3,action='append',default=[],metavar=('charts','subcharts','raw'))
    c.add_argument('--out',type=Path,required=True)
    a=c.parse_args();reg=registry(); observations=defaultdict(lambda:defaultdict(set)); gauges=defaultdict(set)
    for f in a.known:
        for i,seed in enumerate(load(f)):register(reg,seed,dict(source=f.name,i=i))
    base=len(reg.grids); nstart=base
    scan_stats=[];witnesses=[]
    def insert(labels,known,z,hits,tag):
        labels=sorted(map(F,labels));known=sorted(map(F,known));hits=sorted(hits)
        assert hits==[v for v in labels if rational_square(v+z)] and z not in known
        if len(hits)==5:
            w=certificate(labels,known+[z]); print('FIVE',w,flush=True);witnesses.append(w);return
        fixed=normalize(labels,known,dict(tag=tag));gid=register(reg,fixed,dict(tag=tag))
        canon=tuple(r*r for r in reg.grids[gid]['roots'])
        k=F(canon[-1]-canon[0],labels[-1]-labels[0]);b=canon[0]-k*labels[0]
        assert rational_square(k) and all(k*v+b==w for v,w in zip(labels,canon,strict=True))
        ii=tuple(labels.index(v) for v in hits);key=(gid,ii);z0=k*z-b
        assert z0 not in reg.grids[gid]['known']
        observations[key][z0].add(tag);gauges[key].add((k,b))
    seed_bands=[load(p) for p in a.old_seeds]
    for o in load(a.old_frontier)['results']:
        meta=seed_bands[o['band']][o['seed']][2];known=list(map(F,meta['original_four_offsets']))
        for z in set(map(F,o['rows']))-set(known):
            insert(list(map(F,meta['original_five_labels'])),known,z,list(map(F,o['hits'])),'prior-frontier')
    for path in a.extra_observations:
        for v in load(path)['observations']:
            insert(list(map(F,v['labels'])),list(map(F,v['known'])),F(v['extra']),list(map(F,v['hits'])),path.name)
    for charts,subcharts,raw in a.scan:
        data=load(Path(charts)); sub=load(Path(subcharts));done=set();counts=Counter();found=defaultdict(set)
        for line in Path(raw).read_text().splitlines():
            kind,*ff=line.split();vals=list(map(int,ff))
            if kind=='group':
                D,i,m,can,s,h=vals
                assert all(sub[j][0]==D and j not in done for j in range(i,i+m))
                assert sum(len(found[j]) for j in range(i,i+m))==h
                done.update(range(i,i+m));counts.update(checked_chart_candidate_pairs=can*m,
                                                        survivors=s,exact_four_subchart_hits=h)
                continue
            assert kind=='hit'
            i,n,q=vals;D,ps,anchors=sub[i];z=F(n,q)**2
            assert z not in found[i];found[i].add(z)
            assert all(rational_square(z+x) for x in [0,D,*map(F,ps)])
            for j in anchors:
                d,ss,zz=data[j];rr=[F(0),F(d),*map(F,ss)];known=list(map(F,zz))
                if z in known:continue
                hits=[v for v in rr if rational_square(v+z)]
                counts['additional_including_chart_duplicates']+=1
                insert(rr,known,z,hits,Path(raw).name)
        assert len(done)==len(sub)
        scan_stats.append(dict(source=Path(raw).name,**counts))
    fresh=[];links=[];charts={}
    # All graph input charts should have a marked representation in the reference registry.
    assert len(reg.grids)==base
    for (g,ii),extra in sorted(observations.items()):
        row=reg.grids[g];allrows=sorted(row['known']|set(extra))
        cc=[F(row['roots'][i]**2) for i in ii]
        for five in combinations(allrows,5):
            seed=normalize(five,cc,dict(source='Pooled fourth-neighbor transposition',parent=g,
                         offsets=[str(v) for v in five],hits=list(ii)))
            gid=register(reg,seed,dict(parent=g,hit_indices=ii))
            if gid==base+len(fresh):fresh.append(seed)
            links.append([g,list(ii),list(map(str,five)),gid])
            if gid<base:continue
            opt=[]
            for k,b in gauges[g,ii]:
                native=best_chart([(t+b)/k for t in five],[(v-b)/k for v in cc])
                if native:opt.append(native)
            if opt:
                cost,key,zz=min(opt)
                if gid not in charts or cost<charts[gid][0]:charts[gid]=cost,key,zz
    native=[];cases=[]
    for _,(_, (D,rr),zz) in sorted(charts.items()):
        i=len(cases);cases.append([D,list(map(str,rr)),sorted(map(str,zz))])
        native.append(' '.join(map(str,[i,D,*[v for x in rr for v in (x.numerator,isqrt(x.denominator))]])))
    for suffix,content in [('seeds.json',json.dumps(fresh,indent=2)),('charts.json',json.dumps(cases,separators=(',',':'))),
                           ('in','\n'.join(native))]:
        Path(str(a.out)+'.'+suffix).write_text(content+'\n')
    unique={g:len(v) for g,v in observations.items()}
    result=dict(reference_classes=nstart,distinct_four_hits=sum(unique.values()),scans=scan_stats,
                additional_shapes=len(fresh),direct_charts=len(cases),transposes=links,witnesses=witnesses+reg.witnesses)
    Path(str(a.out)+'.receipt.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k not in ['scans','transposes','witnesses']},'witnesses',len(result['witnesses']))

if __name__=='__main__':main()
