"""Transport fourth hits in the five-prime search of the 60 new shapes to their registry gauge."""
import argparse,gzip,json
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from catalog_external_seeds import normalize
from marked_census import read_census
from transpose_search import Registry,rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--previous',type=Path,nargs='+',required=True)
    p.add_argument('--pairs',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args();assert len(o.pairs)%2==0
    gs,_=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(g['roots'],g['known'],{},1)==g['id']
    for f in o.previous:
        for z in json.loads(f.read_bytes()):add(reg,z,{})
    old=len(reg.grids);found=set();fresh=[];obs=[];sources=[]
    for seeds,receipt in zip(o.pairs[::2],o.pairs[1::2]):
        arr=json.loads(seeds.read_bytes());d=sha256(seeds.read_bytes()).hexdigest();sources.append([seeds.name,d,receipt.name,sha256(receipt.read_bytes()).hexdigest()])
        for r in json.loads(gzip.decompress(receipt.read_bytes()))['receipts']:
            assert r['seeds_sha256']==d
            source=arr[r['table']-1];gid=add(reg,source,{'source':'readback'});assert gid<old
            g=reg.grids[gid];zz=g['origins'][-1];sc=F(*zz['gauge_scale']);sh=F(*zz['gauge_shift']);cols=[F(x*x) for x in g['roots']]
            for num,den,hi in r['additional_rows']:
                t=sc*F(num,den)-sh;tag=(gid,t)
                if tag in found:continue
                found.add(tag);where=[i for i,c in enumerate(cols) if rational_square(t+c)]
                assert hi==where and len(where)==4 and t not in g['known']
                assert sum(rational_square(a+b) for a in [*g['known'],t] for b in cols)==24
                k=next(i for i in range(5) if i not in where)
                obs.append(dict(grid=gid,extra=str(t),missing_column=k,missing_sum=str(t+cols[k])))
                out=normalize([*g['known'],t],[cols[i] for i in where],dict(source='five-prime four-cell extension of higher chart',grid=gid,source_compact_roots=g['roots'],additional_offset=str(t),matching_columns=where))
                before=len(reg.grids);idx=add(reg,out,{})
                if idx==before:fresh.append(out)
    Path(str(o.out)+'.json').write_text(json.dumps(dict(sources=sources,initial=old,final=len(reg.grids),distinct_junctions=obs,new=len(fresh),witnesses=reg.witnesses),indent=2)+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(fresh,separators=(',',':'))+'\n')
    print('junctions',len(obs),'new',len(fresh),'full',len(reg.witnesses))
if __name__=='__main__':main()
