"""Verify four-cell elliptic extensions, test their 24/25 defects, and deduplicate all transposed charts."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json,math
from pathlib import Path
from asymmetric_campaign_registry import add
from marked_census import read_census
from transpose_search import Registry,rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--inputs',type=Path,nargs='+',required=True)
    p.add_argument('--previous',type=Path,nargs='*',default=[]);p.add_argument('--out',type=Path,required=True);o=p.parse_args()
    known,info=read_census(o.census);r=Registry()
    for g in known:assert r.add(tuple(g['roots']),list(g['known']),g['origins'][0],1)==g['id']
    for f in o.previous:
        for j,v in enumerate(json.loads(f.read_bytes())):add(r,v,dict(source=f.name,index=j))
    start=len(r.grids);sources=[];rows=[];defects=[];seen=set()
    for f in o.inputs:
        raw=f.read_bytes();entries=json.loads(raw);matches={}
        for j,v in enumerate(entries):
            meta=v[2];idx=meta['grid'];shift=F(meta['additional_offset']);g=known[idx]
            cols=[F(u*u) for u in g['roots']];where=[i for i,c in enumerate(cols) if rational_square(shift+c)]
            assert where==meta['matching_columns'] and len(where)==4 and shift not in g['known']
            key=idx,shift
            if key not in seen:
                seen.add(key)
                all_rows=sorted([*g['known'],shift]);miss=next(i for i in range(5) if i not in where);m=shift+cols[miss]
                # A chart can have a negative missing sum. All 24 marked cells stay nonnegative.
                assert sum(rational_square(x+y) for x in all_rows for y in cols)==24
                defects.append(dict(grid=idx,extra=str(shift),missing_column=miss,missing_sum=str(m)))
            before=len(r.grids);gid=add(r,v,dict(source=f.name,index=j,source_id=idx))
            matches[gid]=matches.get(gid,0)+1
            if gid==before:rows.append(v)
        sources.append(dict(file=f.name,sha256=sha256(raw).hexdigest(),records=len(entries),matches=matches))
    result=dict(census=info,initial=start,final=len(r.grids),sources=sources,distinct_junctions=defects,new_charts=len(rows),witnesses=r.witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(result,indent=2)+'\n');Path(str(o.out)+'.seeds.json').write_text(json.dumps(rows,indent=2)+'\n')
    print('unique 24/25',len(defects),'new',len(rows),'combined witnesses',len(r.witnesses))
if __name__=='__main__':main()
