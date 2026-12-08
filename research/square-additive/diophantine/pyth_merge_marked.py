"""Deconflict all rational marks and independently verify new square-legged classes."""
from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
from asymmetric_campaign_registry import add
from zero_corner_charts import load_census,square_root

def main():
    p=ArgumentParser(description=__doc__);p.add_argument('--inputs',nargs='+',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    o=p.parse_args();r,_=load_census();old=len(r.grids);reports=[];new=[];charts=[]
    for f in o.inputs:
        src=f.read_bytes();hits={}
        for i,rec in enumerate(json.loads(src)):
            k=len(r.grids);idx=add(r,rec,dict(source=f.name,index=i))
            hits[idx]=hits.get(idx,0)+1
            if k==idx:new.append(rec)
        reports.append(dict(filename=f.name,sha256=sha256(src).hexdigest(),matches=hits))
    for g in r.grids:
        if g['id']<old:continue
        offs=sorted(g['known']);c=[F(t*t) for t in g['roots']]
        assert min(c)+min(offs)==0
        ll=[square_root(v+offs[0]) for v in c];rr=[square_root(t-offs[0]) for t in offs]
        assert all(square_root(x*x+y*y)>=0 for x in ll for y in rr)
        charts.append(dict(id=g['id'],five_legs=list(map(str,ll)),four_legs=list(map(str,rr)),origin=g['origins'][0]))
    result=dict(initial_classes=old,final_classes=len(r.grids),reports=reports,witnesses=r.witnesses,charts=charts)
    Path(str(o.out)+'.json').write_text(json.dumps(result,indent=2)+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(new,indent=2)+'\n')
    print('initial',old,'new',len(new),'witnesses',r.witnesses)
if __name__=='__main__':main()
