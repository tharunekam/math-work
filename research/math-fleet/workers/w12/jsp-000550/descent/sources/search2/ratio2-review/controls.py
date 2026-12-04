"""Find and verify exact square roots for both surviving classes and five other controls."""
import argparse
import ast
import hashlib
import json
import math
import subprocess
from pathlib import Path

HERE=Path(__file__).resolve().parent
FIELD=HERE/'field.json'
TARGET=HERE.parents[1]/'general/ratio2/controls.txt'


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--gp',default='gp')
    gp=parser.parse_args().gp
    data=json.loads(FIELD.read_text())
    controls=[ast.literal_eval(s.removeprefix('CONTROL ')) for s in TARGET.read_text().splitlines() if s.startswith('CONTROL ')]
    assert len(controls)==7 and all(len(ix)==1 for _,ix in controls)
    chosen=[]
    for (p,q),[i] in controls:
        mask=0
        for j,g in enumerate(data['quotient_basis_masks']):
            if i>>j&1:
                mask^=g
        chosen.append([p,q,i,mask])
    prep=f"basisraw={data['basis']};thetaraw={data['theta']};cs={chosen};\n"
    code=r"""
pol=x^6+10*x^4-10*x^3+4*x+10;N=nfinit(pol);T=varhigher("sq2",x);
getpoly(v)=Mod(sum(j=1,#v[2],v[2][j]*x^(j-1))/v[1],pol);
getvec(v)={my(z=vector(6,i,polcoef(lift(v),i-1)),d=denominator(z));return([d,d*z]);}
g=apply(getpoly,basisraw);th=getpoly(thetaraw);Rs=[-1,2,3,5,509];
{
for(i=1,#cs,my(PP=cs[i][1],QQ=cs[i][2],M=cs[i][4],alpha=(9*PP-QQ*th)/gcd(9*PP,QQ));
  my(rep=prod(j=1,13,if(bittest(M,j-1),g[j],1)),seen=0);
  for(j=0,31,my(d=prod(k=1,5,if(bittest(j,k-1),Rs[k],1)));
    my(rr=nfroots(N,T^2-alpha/(rep*d)));
    if(#rr,my(r=rr[1]);if(alpha!=d*rep*r^2,error("invalid global square"));print("ROOT ",[PP,QQ,cs[i][3],d,getvec(r)]);seen=1;break));
  if(!seen,error("no exact control")));
}
"""
    run=subprocess.run([gp,'-fq'],input=prep+code,text=True,capture_output=True,check=True)
    assert not run.stderr,run.stderr
    roots=[ast.literal_eval(l.removeprefix('ROOT ')) for l in run.stdout.splitlines() if l.startswith('ROOT ')]
    assert len(roots)==7 and [r[:3] for r in roots]==[cc[:3] for cc in chosen]
    interval0=list(range(5,10))
    interval1=list(range(6,11))
    assert math.prod(interval1)==2*math.prod(interval0)
    assert math.lcm(*interval0)==math.lcm(*interval1)==2520
    print(json.dumps({'inputs':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in (FIELD,TARGET,Path(__file__))},
                      'exact_roots':roots,'centers_7_8_lcm':2520,'centers_7_8_products':[math.prod(interval0),math.prod(interval1)]},indent=2))


if __name__=='__main__':
    main()
