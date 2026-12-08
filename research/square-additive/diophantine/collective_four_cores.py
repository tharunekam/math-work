"""Register every unoriented 4x4 in the augmented common-anchor graph, including cores lacking a fifth side."""
import argparse,gzip,itertools,json,time
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from collective_gap_frontier import native,enrich,conic_moves
from complete_four_by_four import align
from gap_gauge_join import Gauges,exact_members,members
from marked_census import read_census
from transpose_search import Registry,rational_square

def encode(rr,cc):
    r,c=min(align(rr,cc),align(cc,rr))
    return json.dumps([list(map(str,r)),list(map(str,c))],separators=(',',':')).encode()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for s in ['census','out','binary','maps']:p.add_argument('--'+s,type=Path,required=True)
    for s in ['previous','junctions','points']:p.add_argument('--'+s,type=Path,nargs='+',required=True)
    p.add_argument('--multipliers',nargs='*',type=F,default=[]);p.add_argument('--already',type=Path,nargs='*',default=[]);o=p.parse_args();start=time.monotonic()
    gs,_=read_census(o.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for f in o.previous:
        for z in json.loads(f.read_bytes()):add(reg,z,{})
    near={(r['grid'],F(r['extra'])) for f in o.junctions for r in json.loads(f.read_bytes())['distinct_junctions']}
    G=Gauges();seen=set()
    for g in reg.grids:
        rows=sorted(g['known']);cols=[F(v*v) for v in g['roots']];G.insert(rows,cols);G.insert(cols,rows)
        for c in itertools.combinations(cols,4):seen.add(encode(rows,c))
    seen_base=len(seen)
    for f in o.already:
        with gzip.open(f,'rb') as rd:seen.update(line.rstrip(b'\n') for line in rd)
    for gid,z in sorted(near):
        g=reg.grids[gid];r=[*g['known'],z];c=[F(t*t) for t in g['roots']];G.insert(r,c);G.insert(c,r)
    given=len(seen);extra=enrich(G,gs,o.points,o.maps)
    if o.multipliers:
        for j,d in enumerate(G.gaps):G.cols[j].update(conic_moves(G.cols[j],d,o.multipliers))
    order=sorted(range(len(G.gaps)),key=lambda j:len(G.rows[j])*len(G.cols[j]),reverse=True)
    total=0;unique=0;digest=sha256();pairs=0;mx=0;gaps4=0;path=Path(str(o.out)+'.jsonl.gz')
    with path.open('wb') as fout,gzip.GzipFile(fileobj=fout,filename='',mtime=0,mode='wb') as dest:
        for pos,j in enumerate(order):
            R=sorted(G.rows[j]);C=sorted(G.cols[j]);d=G.gaps[j]
            E=native(R,C,o.binary) if len(R)*len(C)>18000 else exact_members(R,C)
            keep=[i for i,v in enumerate(E) if v.bit_count()>=4]
            for a,b in itertools.combinations(keep,2):
                bits=E[a]&E[b];m=bits.bit_count()
                if m<4:continue
                pairs+=1;mx=max(mx,m);rr=[F(0),d,R[a],R[b]]
                for four in itertools.combinations(members(bits),4):
                    cc=[C[k] for k in four];tag=encode(rr,cc);total+=1
                    if tag in seen:continue
                    seen.add(tag);unique+=1;dest.write(tag+b'\n');digest.update(tag+b'\n')
            if (pos+1)%5000==0:print('gauges',pos+1,'fresh',unique,flush=True)
    sr=[o.census,*o.previous,*o.junctions,*o.points,o.maps,*o.already]
    st=dict(inputs=[[p.name,sha256(p.read_bytes()).hexdigest()] for p in sr],base_charts=len(reg.grids),unoriented_four_cores_in_base=seen_base,previous_unoriented=given,
        gauges=len(G.gaps),extra_three_square_rows=extra,multipliers=list(map(str,o.multipliers)),row_pairs_with_four=pairs,max_common_columns=mx,
        raw_four_by_four_placements=total,new_unoriented_cores=unique,uncompressed_sha256=digest.hexdigest(),gzip_sha256=sha256(path.read_bytes()).hexdigest(),seconds=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n');print('placements',total,'new',unique,'common max',mx,'size',path.stat().st_size,flush=True)
if __name__=='__main__':main()
