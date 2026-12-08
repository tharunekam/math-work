"""Choose integer-gap charts for the newly transposed higher-degree records and check all five targets."""
import argparse,gzip,json,math,subprocess,time
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from asymmetric_four_merge import best_chart
from asymmetric_direct_verify import verify
from hashlib import sha256

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--seeds',type=Path,required=True);p.add_argument('--maps',type=Path,required=True)
    p.add_argument('--extra-source-seeds',nargs='*',type=Path,default=[]);p.add_argument('--binary',type=Path,required=True);p.add_argument('--lo',type=int,default=1);p.add_argument('--bound',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();seeds=json.loads(o.seeds.read_bytes());ref=defaultdict(set)
    for gid,D,_,_,scale,shift in json.loads(gzip.decompress(o.maps.read_bytes())):ref[gid].add((F(scale),F(shift)))
    matches={tuple(row[2]['source_compact_roots']):row[2]['grid'] for row in seeds if 'source_compact_roots' in row[2]}
    for f in o.extra_source_seeds:
        for _,roots,meta in json.loads(f.read_bytes()):
            if tuple(roots) not in matches:continue
            a,b,c,_=meta['cell_roots'];low=min(a*a,b*b) if meta['transposed'] else 0
            sc=F(*meta['square_scale']);shift=-sc*(low+F(meta['anchor']))
            gid=matches[tuple(roots)];ref[gid].add((sc,shift))
    cases={};source=[]
    for idx,(marks,roots,meta) in enumerate(seeds):
        labels=list(map(F,meta['original_five_labels']));opposite=list(map(F,meta['original_four_offsets']))
        choices=[]
        for sc,shift in [(F(1),F(0)),*sorted(ref[meta['grid']])]:
            route=best_chart([(v-shift)/sc for v in labels],[(v+shift)/sc for v in opposite])
            if not route:continue
            cost,key,rows=route;D,extra=key
            if D*o.bound**2>=2**64 or any(abs(v.numerator)>=2**63 or math.isqrt(v.denominator)>=2**31 for v in extra):continue
            choices.append((cost,key,rows))
        assert choices,idx
        _,key,zz=min(choices);rows=cases.setdefault(key,set());rows.update(zz);assert len(rows)==4
        source.append((idx,key))
    keys=sorted(cases);index={v:i for i,v in enumerate(keys)};charts=[];wire=[]
    for i,(D,extra) in enumerate(keys):
        assert len(extra)==3
        numbers=[i,D,*[v for z in extra for v in [z.numerator,math.isqrt(z.denominator)]]]
        wire.append(' '.join(map(str,numbers)))
        charts.append([D,list(map(str,extra)),list(map(str,sorted(cases[(D,extra)])))])
    f=Path(str(o.out)+'.charts.json');f.write_text(json.dumps(charts,separators=(',',':'))+'\n')
    stream=('\n'.join(wire)+'\n').encode();start=time.monotonic();raw=Path(str(o.out)+'.raw')
    with raw.open('wb') as h:subprocess.run([o.binary.resolve(),str(o.lo),str(o.bound)],input=stream,stdout=h,check=True)
    r=verify(f,raw,o.lo,o.bound);r.update(seeds_sha256=sha256(o.seeds.read_bytes()).hexdigest(),mapped_sources=[[i,index[k]] for i,k in source],elapsed=time.monotonic()-start)
    Path(str(o.out)+'.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    print(len(source),'seeds',len(charts),'charts',r['totals'],'witnesses',r['witnesses'],flush=True)
if __name__=='__main__':main()
