"""Mine all three-square points over new asymmetric root-height bands and transpose any new four-cell rows."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
import gzip,json,math,subprocess,time
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize,sqrt_fraction
from marked_census import read_census
from transpose_search import Registry,rational_square
from asymmetric_campaign_registry import add

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--files',nargs='+',type=Path,required=True)
    p.add_argument('--census',type=Path,required=True);p.add_argument('--binary',type=Path,required=True);p.add_argument('--lo',type=int,default=1);p.add_argument('--bound',type=int,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();gs,info=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(tuple(g['roots']),list(g['known']),g['origins'][0],1)==g['id']
    charts=[];sources=[];cases=defaultdict(list)
    for f in o.files:
        buf=f.read_bytes();data=json.loads(buf);sources.append(dict(name=f.name,sha256=sha256(buf).hexdigest(),rows=len(data)))
        for j,row in enumerate(data):
            _,roots,meta=row;gid=add(reg,row,dict(source=f.name,index=j));assert gid<len(gs)
            a,b,c,d=meta['cell_roots'];low,high=(a*a,b*b) if meta['transposed'] else (0,c*c-a*a);D=high-low
            others=sorted({F(v)-low for v in meta['original_five_labels']}-{F(0),F(D)})
            assert D>0 and len(others)==3
            scale=F(*meta['square_scale']);anchor=F(meta['anchor']);cols=[F(z*z) for z in gs[gid]['roots']]
            gap_gcd=math.gcd(*(x*x-roots[0]**2 for x in roots))
            sc=F(reg.grids[gid]['unit'],gap_gcd);ct=cols[0]-sc*roots[0]**2
            marked=sorted(F(v)+low for v in meta['original_four_offsets'])
            assert {sc*scale*(z-low-anchor)-ct for z in marked}==gs[gid]['known']
            idx=len(charts);charts.append((gid,D,others,marked,sc*scale,-sc*scale*(low+anchor)-ct))
            for k,z in enumerate(others):cases[D,z].append((idx,k))
    keys=sorted(cases);req=[]
    for ix,(D,t) in enumerate(keys):
        d=math.isqrt(t.denominator);assert d*d==t.denominator and abs(t.numerator)<2**63
        req.append(' '.join(map(str,[ix,D,*([t.numerator,d]*3)])))
    payload=('\n'.join(req)+'\n').encode();start=time.monotonic()
    raw=subprocess.check_output([o.binary.resolve(),str(o.lo),str(o.bound)],input=payload)
    Path(str(o.out)+'.raw.gz').write_bytes(gzip.compress(raw,mtime=0));hits=defaultdict(set);blocks=[]
    for line in raw.decode().splitlines():
        tag,*f=line.split();v=list(map(int,f))
        if tag=='hit':
            ix,n,q=v;t=F(n*n,q*q);D,z=keys[ix]
            assert o.lo<=q<=o.bound and math.gcd(n,q)==1 and rational_square(t+D) and rational_square(t+z)
            hits[ix].add(t)
        else:blocks.append(v)
    new={};full=[];rows=[];families=[];matched=0;source_candidates=0
    for ix,key in enumerate(keys):
        D,z=key;xs=sorted(hits[ix])
        families.append([D,str(z),list(map(str,xs))])
        for i,k in cases[key]:
            gid,_,other,marked,scale,shift=charts[i];assert key==(D,other[k]);old=set(marked)
            controls={v for v in old if o.lo<=sqrt_fraction(v).denominator<=o.bound};assert controls<=hits[ix];matched+=len(controls)
            cols=[F(q*q) for q in gs[gid]['roots']]
            for xt in xs:
                if xt in old:continue
                source_candidates+=1;ct=sum(rational_square(xt+v) for v in other)
                if ct<2:continue
                rt=scale*xt+shift;hi=[j for j,c in enumerate(cols) if rational_square(rt+c)];assert len(hi)==ct+2 and rt not in gs[gid]['known']
                tag=gid,rt
                if tag in new:continue
                new[tag]=hi
                if len(hi)==5:
                    cert=certificate([*gs[gid]['known'],rt],cols);full.append(cert);print('FIVE',json.dumps(cert),flush=True);continue
                rows.append(normalize([*gs[gid]['known'],rt],[cols[j] for j in hi],dict(source='three-square denominator extension of asymmetric chart',grid=gid,source_compact_roots=gs[gid]['roots'],additional_offset=str(rt),matching_columns=hi,original_small_coordinate=str(xt),integer_gap=D,third_gap=str(z))))
    compact=(json.dumps(families,separators=(',',':'))+'\n').encode();Path(str(o.out)+'.points.json.gz').write_bytes(gzip.compress(compact,mtime=0))
    chartbuf=(json.dumps([[gid,D,list(map(str,extra)),list(map(str,known)),str(scale),str(shift)] for gid,D,extra,known,scale,shift in charts],separators=(',',':'))+'\n').encode()
    Path(str(o.out)+'.maps.json.gz').write_bytes(gzip.compress(chartbuf,mtime=0))
    st=dict(inputs=sources,census_sha256=info['compressed_sha256'],minimum_denominator=o.lo,bound=o.bound,charts=len(charts),distinct_triples=len(keys),native_input_sha256=sha256(payload).hexdigest(),native_raw_sha256=sha256(raw).hexdigest(),
            seconds=time.monotonic()-start,distinct_three_hits=sum(len(v) for v in hits.values()),known_hits_across_charts=matched,inspected_nonmarked_triples=source_candidates,
            four_cell_offsets=len(rows),full_five=full,native_blocks=blocks,points_sha256=sha256(compact).hexdigest(),maps_sha256=sha256(chartbuf).hexdigest())
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
    print(st['charts'],st['distinct_triples'],st['distinct_three_hits'],st['four_cell_offsets'],len(full),flush=True)
if __name__=='__main__':main()
