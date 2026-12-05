"""All-degree elementary obstructions and bounded direct successes on the frozen 210-curve catalog."""
import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import sympy as S
root=Path(__file__).resolve().parent
def try_m(a,b,c,x,m,z,known):
    X=(Q(b-a)*z*z-4*b)/(4*a*b)
    if X.denominator!=1 or X<=0:return None
    h=int(X); F=(a*h+1)*(b*h+1)*(c*h+1)
    y=isqrt(F)
    return dict(m=m,x=h,new=h not in known,root=y) if y*y==F else None

def main():
    rows=json.loads((root/'../chebyshev/prior-models.json').read_text())['models']
    result=[];stats={}
    for r in rows:
        a,b,c=r['abc']; marks=r['x']
        for x in marks:
            z=Q(4*(c*x+1),b*x+1)-2;D=z.denominator
            row=dict(abc=r['abc'],anchor=x,mark_count=len(marks),z=str(z),hits=[])
            def record(kind):
                row['result']=kind
                stats[kind]=stats.get(kind,0)+1;result.append(row)
            if D>1:
                m=1;v,w=Q(2),z
                while 4*(b-a)%D**(2*m)==0:
                    ans=try_m(a,b,c,x,m,w,marks)
                    if ans:row['hits'].append(ans)
                    v,w=w,z*w-v;m+=1
                row['max_possible_m']=m-1
                record('complete_denominator');continue
            zz=int(z)
            for p,e in S.factorint(4*a*b).items():
                mod=p**e;v,w=2%mod,zz%mod;initial=(v,w)
                i=0;allowed=[]
                while True:
                    if ((b-a)*v*v-4*b)%mod==0:allowed.append(i)
                    v,w=w,(zz*w-v)%mod
                    i+=1
                    if (v,w)==initial:break
                if not allowed:
                    row.update(dict(obstructing_modulus=mod,period=i))
                    record('complete_period');break
            else:
                v,w=2,zz
                for m in range(1,65):
                    ans=try_m(a,b,c,x,m,w,marks)
                    if ans:row['hits'].append(ans)
                    v,w=w,zz*w-v
                record('direct_m1_to_64')
    print(json.dumps(dict(stats=stats,rows=result),separators=(',',':')))
if __name__=='__main__':main()
