"""Identify fixed five-row candidates whose three additional rows have five pairwise common columns."""
import argparse,itertools,json
from fractions import Fraction as F
from pathlib import Path
from asymmetric_campaign_registry import add
from catalog_external_seeds import normalize
from gap_gauge_join import Gauges,exact_members,members
from marked_census import read_census
from transpose_search import Registry,rational_square

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for z in ['census','pre','summary','out']:p.add_argument('--'+z,type=Path,required=True)
    p.add_argument('--junctions',type=Path,nargs='+',required=True);o=p.parse_args()
    gs,_=read_census(o.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for z in json.loads(o.pre.read_bytes()):add(reg,z,{})
    near=set((t['grid'],F(t['extra'])) for f in o.junctions for t in json.loads(f.read_bytes())['distinct_junctions'])
    G=Gauges();found=[]
    for g in reg.grids:
        r=g['known'];c=[F(z*z) for z in g['roots']];G.insert(r,c);G.insert(c,r)
    for gid,t in sorted(near):
        g=gs[gid];r=[*g['known'],t];c=[F(z*z) for z in g['roots']];G.insert(r,c);G.insert(c,r)
    for gid,*_ in (r for r in json.loads(o.summary.read_bytes())['records'] if r[-1]):
        d=G.gaps[gid];rows=sorted(G.rows[gid]);cols=sorted(G.cols[gid]);ed=exact_members(rows,cols)
        for i,j,k in itertools.combinations(range(len(rows)),3):
            ab,ac,bc=ed[i]&ed[j],ed[i]&ed[k],ed[j]&ed[k]
            if min(x.bit_count() for x in (ab,ac,bc))<5:continue
            triple=ab&ac;fixed=[F(0),d,rows[i],rows[j],rows[k]]
            common=[cols[z] for z in members(triple)];fringes=[[cols[z] for z in members(x&~triple)] for x in (ab,ac,bc)]
            case=dict(gauge=gid,gap=str(d),five_rows=list(map(str,fixed)),common_columns=list(map(str,common)),fringe_columns=[[str(z) for z in rr] for rr in fringes])
            if len(common)==4:
                zz=normalize(fixed,common,dict(source='pairwise five-common triangle',gauge=gid))
                case['compact_id']=add(reg,zz,{})
            found.append(case)
    o.out.write_text(json.dumps(found,indent=2)+'\n');print(found)
if __name__=='__main__':main()
