"""Check the two high-aspect complex localization disks directly over Q.

None of the phase interval bounds or conditional spacing weights are used.
"""
from fractions import Fraction as F
from math import comb,prod
from pathlib import Path
import json
from check_first_two_poles import numerator,ev
from independent_anchor_schur import primitive,schur
here=Path(__file__).resolve().parent
def disk(p,c,r):
    q=[sum(comb(j,i)*v*c**(j-i) for j,v in enumerate(p) if j>=i) for i in range(len(p))]
    return schur(primitive(q),r)
def run():
    rows=[]
    for k in [3,4,5,6,8,10]:
        for multiplier in [100000,1000000]:
            m=multiplier*k*k;a=m-k
            p=numerator(k,m,k);u1=1+F(a,m*(k-1));u2=1+F(a+1,m*(k-2))
            radius=(u2-u1)/4
            dc=[disk(p,u,radius) for u in (u1,u2)]
            assert all(v['interior']==1 and v['boundary']==0 for v in dc)
            A=F(k-1,m*a)**(k-1)*prod(m-s for s in range(2,k+1));scale=u1*A
            # Both tested roots lie to the RIGHT of their own poles.
            for u in [u1,u2]:
                assert ev(p,u)*ev(p,u+radius)<0
            inv=F(1,100)
            assert scale*(1+inv)<radius
            assert ev(p,u1+scale*(1-inv))*ev(p,u1+scale*(1+inv))<0
            rows.append({'k':k,'m':m,'exact_scaled_displacement_bounds':['99/100','101/100'],
                         'disk_radius':str(radius),'Schur':dc})
        print(k,'both pole-centered disks, right-sided zeros, and exact displacement brackets passed',flush=True)
    (here/'HIGH_ASPECT_DISKS_CHECK.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':run()
