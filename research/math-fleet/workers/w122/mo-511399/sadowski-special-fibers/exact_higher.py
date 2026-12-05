"""Remove the height restriction on higher Pell specializations with certified full rank points."""
from pathlib import Path
from math import prod,isqrt,gcd
from fractions import Fraction
import json,sys
from wide_proof import lattice
from census_height import torsion_bound
from certify_prescribed import lower_rank
from check_archimedean_9932 import angles_and_period,verify_lattice,ctx
root=Path(__file__).resolve().parent

def exact(seed,index):
    dsc=json.loads((root/f'higher-descent-{seed}-{index}.json').read_text());rankdata=json.loads((root/f'higher-rank-{seed}-{index}.json').read_text());r=rankdata['upper'];points=rankdata['points'];assert r==rankdata['lower']==len(points) and 1<=r<=7
    t=dsc['t'];b=12*t+7;c=12*t*t+19*t+8;abc=[1,b,c];u,v,w=b,c,b*c;D=16*((v-u)*(w-v)*(w-u))**2;remaining=D;fs=[]
    for q in sorted(set(dsc['primes'])|{2}):
        e=0
        while remaining%q==0:remaining//=q;e+=1
        if e:fs.append([q,e])
    assert remaining==1;F=prod(p**(e%12) for p,e in fs);R=prod(p for p,e in fs if e%12);assert F>=3 and D<R**10
    a2=u+v+w;a4=u*v+v*w+w*u;a6=u*v*w;C=max(1+2*a4+8*a6+abs(a4*a4-4*a2*a6),4*(1+a2+a4+a6));assert C<10**1200
    for xp,yp in points:
        x,y=map(Fraction,[xp,yp]);assert y*y==prod(x+z for z in [u,v,w]);assert max(abs(x.numerator),x.denominator)<10**1000
    good=torsion_bound([u,v,w]);g=gcd(good[0][1],good[1][1]);assert g<=100
    kl,words=lower_rank(abc,points,fs);assert kl==r
    delta=9**6*(D//16);a=81*a4-27*a2*a2;logupper=lambda n:3*len(str(n));c1=11*(isqrt(delta)+1)*(8+logupper(delta))**4;c2=10**4*max(16*a*a,256*delta);HH=5*10**64*c1*logupper(c1)*(c1+logupper(c2));logXdigits=len(str(HH));assert HH<10**logXdigits
    periodDigits=1
    while 4*10**(2*periodDigits)<=w-u:periodDigits+=1
    p=16*r+3;h1=p+(logXdigits+1)//2+2;h2=p+3;s1=(r+1)*h1+12;s2=(r+1)*h2+12;ctx.prec=4*(s1+170);angles,period=angles_and_period(abc,points);assert period*10**periodDigits>1
    one=lattice(angles,s1,h1);two=lattice(angles,s2,h2);cuts=[2*(p+periodDigits+a['scaleDigits']-a['heightDigits']) for a in [one,two]];assert cuts[0]<100000
    finite=json.loads((root/f'higher-projection-{seed}-{index}-700.json').read_text());assert finite['exponent']==700 and cuts[1]<700 and 2*periodDigits+4<700
    rec=dict(abc=abc,t=t,rank=r,discriminant_factors=fs,good_primes=good,kummer_words=words,logXDigits=logXdigits,periodDigits=periodDigits,coefficientExponent=p,cuts=cuts,runs=[one,two],marks=finite['marks']);(root/f'higher-exact-{seed}-{index}.json').write_text(json.dumps(rec,separators=(',',':'))+'\n');print(seed,index,t,r,logXdigits,periodDigits,cuts,[x for x,y in finite['marks']],flush=True)
if __name__=='__main__':exact(*map(int,sys.argv[1:]))
