"""Form every five-row subset common to four columns, including combinations of several independently found shifts."""
import argparse,json,math
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from asymmetric_campaign_registry import add
from catalog_external_seeds import normalize
from marked_census import read_census
from transpose_search import Registry,rational_square
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--previous',type=Path,nargs='*',default=[])
    p.add_argument('--sources',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args();gs,info=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(tuple(g['roots']),list(g['known']),g['origins'][0],1)==g['id']
    for f in o.previous:
        for j,z in enumerate(json.loads(f.read_bytes())):add(reg,z,dict(source=f.name,index=j))
    base=len(reg.grids);groups=defaultdict(set);sources=[]
    for f in o.sources:
        raw=f.read_bytes();sources.append([f.name,sha256(raw).hexdigest()])
        for record in json.loads(raw):
            m=record[2];gid=m['grid'];v=F(m['additional_offset']);cols=[F(t*t) for t in gs[gid]['roots']]
            where=tuple(i for i,c in enumerate(cols) if rational_square(v+c));assert len(where)==4 and list(where)==m['matching_columns'] and v not in gs[gid]['known']
            groups[gid,where].add(v)
    evidence=[];fresh=[];genuine=0;total=0
    for (gid,which),found in sorted(groups.items()):
        vals=sorted(found|gs[gid]['known']);cols=[F(gs[gid]['roots'][k]**2) for k in which];assert all(rational_square(x+y) for x in vals for y in cols)
        ids=[]
        for five in combinations(vals,5):
            if len(set(five)&found)<2:continue
            total+=1;k=len(reg.grids);row=normalize(five,cols,dict(source='pooled independent fourth-neighbour observations',grid=gid,matching_columns=which,used_additional_offsets=list(map(str,sorted(set(five)&found)))))
            idx=add(reg,row,dict(source='pooled fourth-neighbour observations',grid=gid,used=list(map(str,five))));ids.append(idx)
            if idx==k:fresh.append(row)
        if len(found)>1:genuine+=1;evidence.append(dict(grid=gid,hit_indices=which,additional_offsets=list(map(str,sorted(found))),result_ids=ids))
    st=dict(initial_catalogue=base,final_catalogue=len(reg.grids),census_sha256=info['compressed_sha256'],sources=sources,multi_extension_groups=genuine,
            new_five_subsets=total,new_classes=len(fresh),groups=evidence,witnesses=reg.witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(st,indent=2)+'\n');Path(str(o.out)+'.seeds.json').write_text(json.dumps(fresh,indent=2)+'\n')
    print(genuine,'multi-hit groups',total,'new combinations',len(fresh),'new shapes',len(reg.witnesses),'witnesses')
if __name__=='__main__':main()
