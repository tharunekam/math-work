"""Merge exact point records and independently verify their rational ordinates and row scores."""
import argparse,json,math
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from half_classes import registry

def square(r):return r>=0 and math.isqrt(r.numerator)**2==r.numerator and math.isqrt(r.denominator)**2==r.denominator

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--base',type=Path,required=True);ap.add_argument('--old',type=Path,required=True);ap.add_argument('--new',type=Path,nargs='+',required=True);ap.add_argument('--out',type=Path,required=True);o=ap.parse_args();B=json.loads(o.base.read_bytes());G=registry([o.base.parent/n for n,h in B['sources']]);rows={};aux={}
    for i,t,v in json.loads(o.old.read_bytes())['extra_points']:rows[i,F(t)]=v
    for p in o.new:
        for i,t,v,q,s,h,d in json.loads(p.read_bytes())['extra_points']:
            g=G[i];c=[F(x*x) for x in g['roots']];x=F(t);q=F(q);s=F(s)
            assert q in g['known'] and s in {q+b for b in c} and s>0 and x==q+s*F(h,d*d)
            ys=[x+b for b in c];assert all(ys) and square(math.prod(ys)) and v==sum(map(square,ys)) and (i,x) not in rows
            rows[i,x]=v;y=math.prod(ys);aux[i,x]=str(F(math.isqrt(y.numerator),math.isqrt(y.denominator)))
    res=dict(inputs=[[p.name,sha256(p.read_bytes()).hexdigest()] for p in [o.old,*o.new]],new_ordinates=[[i,str(t),v] for (i,t),v in sorted(aux.items())],extra_points=[[i,str(t),v] for (i,t),v in sorted(rows.items())]);o.out.write_text(json.dumps(res,separators=(',',':'))+'\n');print('new',len(aux),'total',len(rows))
if __name__=='__main__':main()
