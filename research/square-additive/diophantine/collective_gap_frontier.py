"""Close the common-anchor graph under observed extra rows and a finite set of rational conic moves."""
import argparse,gzip,itertools,json,subprocess,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from catalog_external_seeds import normalize,sqrt_fraction
from gap_gauge_join import Gauges,exact_members,five,members
from marked_census import read_census
from transpose_search import Registry,rational_square

def enrich(G,gs,files,maps):
    points=defaultdict(set);seen=defaultdict(set)
    if not files:return 0
    for f in files:
        for d,z,xs in json.loads(gzip.decompress(f.read_bytes())):points[d,F(z)].update(map(F,xs))
    for gid,d,ext,marks,s,h in json.loads(gzip.decompress(maps.read_bytes())):
        sc,sh=F(s),F(h);old=set(map(F,marks))
        for v in ext:seen[gid].update(sc*x+sh for x in points[d,F(v)]-old)
    for gid,xx in seen.items():
        g=gs[gid];r=g['known'];c=[F(x*x) for x in g['roots']]
        for a,b in itertools.combinations(sorted(r),2):
            j,sc=G.locate(b-a);G.rows[j].update(sc*(x-a) for x in xx)
        for x in xx:
            hit=[y for y in c if rational_square(x+y)];assert len(hit)>=3
            for a,b in itertools.combinations(hit,2):
                j,sc=G.locate(b-a);G.cols[j].add(sc*(x+a))
    return sum(map(len,seen.values()))

def conic_moves(cs,d,factors):
    new=set()
    for c in cs:
        v=sqrt_fraction(c)+sqrt_fraction(c+d)
        for f in factors:
            a=v*f;new.add((a-d/a)**2/4)
    return new

def native(rows,cols,binary):
    request=' '.join(map(str,[len(rows),len(cols),*rows,*cols]))+'\n'
    data=subprocess.check_output([binary.resolve()],input=request.encode())
    edges=[int(s,16) for s in data.splitlines()]
    assert len(edges)==len(rows) and all(e.bit_length()<=len(cols) for e in edges)
    return edges

def frontier(reg,rows,cols,d,edges,j,fresh,counts,limit):
    ids=[i for i,v in enumerate(edges) if v.bit_count()>=4];later=[set() for _ in rows];common={}
    for i,k in itertools.combinations(ids,2):
        x=edges[i]&edges[k]
        if x.bit_count()>=4:later[i].add(k);common[i,k]=x
    for (i,k),x in common.items():
        for h in sorted(later[i]&later[k]):
            y=x&edges[h]
            if y.bit_count()!=4:continue
            counts['four_common_triangles']+=1
            if len(fresh)>=limit:continue
            z=normalize([F(0),d,rows[i],rows[k],rows[h]],[cols[t] for t in members(y)],dict(source='common-anchor incidence closure',gauge_index=j,anchor_gap=str(d)))
            before=len(reg.grids);idx=add(reg,z,{'source':'common-anchor closure','gauge':j})
            if idx==before:fresh.append(z)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    for z in ['census','out','binary']:ap.add_argument('--'+z,type=Path,required=True)
    for z in ['previous','junctions']:ap.add_argument('--'+z,type=Path,nargs='+',required=True)
    ap.add_argument('--maps',type=Path);ap.add_argument('--points',type=Path,nargs='*',default=[])
    ap.add_argument('--multipliers',nargs='*',type=F,default=[]);ap.add_argument('--save-limit',type=int,default=0)
    o=ap.parse_args();started=time.monotonic();gs,_=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(g['roots'],g['known'],{},1)==g['id']
    for f in o.previous:
        for i,z in enumerate(json.loads(f.read_bytes())):add(reg,z,dict(input=f.name,index=i))
    initial=len(reg.grids);near=set()
    for f in o.junctions:
        for v in json.loads(f.read_bytes())['distinct_junctions']:near.add((v['grid'],F(v['extra'])))
    G=Gauges()
    for g in reg.grids:
        c=[F(z*z) for z in g['roots']];G.insert(g['known'],c);G.insert(c,g['known'])
    for gid,t in sorted(near):
        g=reg.grids[gid];r=[*g['known'],t];c=[F(z*z) for z in g['roots']];G.insert(r,c);G.insert(c,r)
    print('base gauges',len(G.gaps),flush=True);n=enrich(G,gs,o.points,o.maps);print('merged three-square rows',n,flush=True)
    if o.multipliers:
        for j,d in enumerate(G.gaps):G.cols[j].update(conic_moves(G.cols[j],d,o.multipliers))
    order=sorted(range(len(G.gaps)),key=lambda j:len(G.rows[j])*len(G.cols[j]),reverse=True)
    sizes=[(j,len(G.rows[j]),len(G.cols[j])) for j in order];pairs=sum(r*c for _,r,c in sizes)
    print('cells',pairs,'largest',sizes[:5],flush=True)
    counts=Counter();fresh=[];ww=[];rec=sha256()
    for pos,j in enumerate(order):
        d=G.gaps[j];rows=sorted(G.rows[j]);cols=sorted(G.cols[j]);assert 0 not in rows and d not in rows
        edges=native(rows,cols,o.binary) if len(rows)*len(cols)>18000 else exact_members(rows,cols)
        if pos<3:
            step=max(1,len(rows)//30);assert exact_members(rows[::step],cols)==edges[::step]
        metrics,w=five(rows,cols,d,edges);counts.update(dict(zip(['edges','degree_five_rows','common_five_pairs','candidate_triangles'],metrics)))
        if w:ww.extend(w);Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
        if o.save_limit:frontier(reg,rows,cols,d,edges,j,fresh,counts,o.save_limit)
        rec.update((json.dumps([j,len(rows),len(cols),*metrics])+'\n').encode())
        if (pos+1)%5000==0:print('finished gauges',pos+1,'new rectangles',len(fresh),flush=True)
    src=[o.census,*o.previous,*o.junctions,*o.points]+([o.maps] if o.maps else [])
    st=dict(sources=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in src],initial_charts=initial,junctions=len(near),squareclasses=len(G.gaps),
        anchor_placements=sum(G.inputs),three_square_rows=n,multipliers=list(map(str,o.multipliers)),tested_pairs=pairs,counts=counts,
        recording_limit=o.save_limit,new_charts=len(fresh),coverage_sha256=rec.hexdigest(),witnesses=ww+reg.witnesses,seconds=time.monotonic()-started)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print('new',len(fresh),'full',len(st['witnesses']),dict(counts),'seconds',st['seconds'],flush=True)
if __name__=='__main__':main()
