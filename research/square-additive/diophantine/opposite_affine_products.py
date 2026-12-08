"""Match additive square rectangles through oppositely oriented affine changes on their row and column labels."""
import argparse,itertools,json,math
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
from marked_census import read_census
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from transpose_search import Registry,rational_square

def key(rows,cols,sign_row,sign_col):
    r=sorted(sign_row*t for t in rows)
    c=sorted(sign_col*t for t in cols)
    scale=r[-1]-r[0]
    return tuple((v-r[0])/scale for v in r),tuple((v-c[0])/scale for v in c)

def quadratic(rows,cols,s,t,u):
    return [s*r*r+(t+u)*r for r in rows],[-s*c*c+(t+u)*c for c in cols]

def controls():
    rows=list(map(F,[-2,0,3,9]));cols=list(map(F,[-1,0,1,7,11]))
    for s,t,u in [(F(-4,9),F(2),F(7)),(F(9,4),F(3),F(11))]:
        rr=[s*r+t for r in rows];cc=[-s*c+u for c in cols];sgn=1 if s>0 else -1
        assert key(rows,cols,sgn,-sgn)==key(rr,cc,1,1)
        a,b=quadratic(rows,cols,s,t,u)
        assert all(a[i]+b[j]==(r+c)*(rr[i]+cc[j]) for i,r in enumerate(rows) for j,c in enumerate(cols))
        assert len(set(a))==4 and len(set(b))==5

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--census',type=Path,required=True);p.add_argument('--previous',type=Path,nargs='+',required=True)
    p.add_argument('--junctions',type=Path,nargs='+',required=True);p.add_argument('--out',type=Path,required=True);o=p.parse_args();controls()
    gs,_=read_census(o.census);reg=Registry()
    for g in gs:assert reg.add(g['roots'],g['known'],{},1)==g['id']
    for f in o.previous:
        for j,z in enumerate(json.loads(f.read_bytes())):add(reg,z,dict(source=f.name,index=j))
    def chart(g):return tuple(sorted(g['known'])),tuple(F(z*z) for z in g['roots'])
    rec=[(*chart(g),('marked',g['id'])) for g in reg.grids]
    near=set()
    for f in o.junctions:
        for x in json.loads(f.read_bytes())['distinct_junctions']:near.add((x['grid'],F(x['extra'])))
    for i,v in sorted(near):
        r,c=chart(gs[i]);a=tuple(sorted((*r,v)))
        assert sum(rational_square(y+z) for y in a for z in c)==24
        rec.append((a,c,('near',i,str(v))))
        rec.append((c,a,('transpose',i,str(v))))
    by=defaultdict(list)
    for j,(r,c,_) in enumerate(rec):by[key(r,c,1,1)].append(j)
    counts=Counter();new=[];full=[];match=[]
    for i,(r,c,origin) in enumerate(rec):
        for sign in [-1,1]:
            for j in by.get(key(r,c,sign,-sign),[]):
                if j<i:continue
                R,C,target=rec[j]
                s=sign*(max(R)-min(R))/(max(r)-min(r))
                t=min(R)-min(s*x for x in r);u=min(C)-min(-s*x for x in c)
                assert {s*x+t for x in r}==set(R) and {-s*x+u for x in c}==set(C)
                a,b=quadratic(r,c,s,t,u)
                assert all(a[k]+b[l]==(x+y)*(s*x+t-s*y+u) for k,x in enumerate(r) for l,y in enumerate(c))
                counts['aligned_'+str(len(r))]+=1
                if len(set(a))<len(r) or len(set(b))<len(c):counts['degenerate']+=1;continue
                cells=[[rational_square(x+y) for y in b] for x in a];score=sum(map(sum,cells));counts['score_'+str(score)]+=1
                match.append([origin,target,str(s),str(t),str(u),len(a),score])
                if score==25:full.append(certificate(a,b));print('FIVE',json.dumps(full[-1]),flush=True)
                rectangles=[]
                if len(a)==4 and score==20:rectangles.append((b,a))
                if len(a)==5:
                    for ii in itertools.combinations(range(5),4):
                        if all(all(cells[k]) for k in ii):rectangles.append((b,[a[k] for k in ii]))
                        if all(all(z[k] for z in cells) for k in ii):rectangles.append((a,[b[k] for k in ii]))
                for labs,offs in rectangles:
                    record=normalize(labs,offs,dict(source='product of oppositely scaled affine chart pair',first=origin,second=target,slope=str(s),row_translation=str(t),col_translation=str(u)))
                    before=len(reg.grids);idx=add(reg,record,{'source':'product'},2)
                    if idx==before:new.append(record)
    out=dict(marked_inputs=len(rec)-2*len(near),junction_inputs=len(near),five_chart_orientations=2*len(near),counts=counts,matches=match,new_rectangles=len(new),witnesses=full+reg.witnesses)
    Path(str(o.out)+'.json').write_text(json.dumps(out,indent=2)+'\n')
    Path(str(o.out)+'.seeds.json').write_text(json.dumps(new,indent=2)+'\n')
    print({k:v for k,v in out.items() if k!='matches'},flush=True)
if __name__=='__main__':main()
