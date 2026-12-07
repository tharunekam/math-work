"""Exact two-variable certificate for any heavy six-cycle with three opposite-pair outside classes."""
from fractions import Fraction as F
import json

def visit(p0,p1,d0,d1,stats):
    # x=p/3+d is largest of the three opposite-phase masses.
    x1=p1/3+d1
    first=x1*(F(1,3)-3*d0/2)/4
    second=(1-p0)*x1/4+F(27,1024)*(1-p0)**2
    cap=F(399,20000)
    if min(first,second)<=cap:
        stats[0]+=1
        stats[1]+=first<=second
        stats[2]=max(stats[2],min(first,second))
        return
    assert max(p1-p0,d1-d0)>F(1,100000), (p0,p1,d0,d1)
    if p1-p0>=d1-d0:
        q=(p0+p1)/2
        visit(p0,q,d0,d1,stats)
        visit(q,p1,d0,d1,stats)
    else:
        q=(d0+d1)/2
        visit(p0,p1,d0,q,stats)
        visit(p0,p1,q,d1,stats)

def main():
    M=F(399,20000)
    alpha=F(1,3)+F(7,100)
    assert alpha*(F(1,2)-alpha)/2<M
    assert (F(1,3)+F(7,50))/24<M
    assert F(1,54)<M<F(1,50)
    stats=[0,0,F(0)]
    visit(F(2,3),F(1),F(0),F(7,75),stats)
    print(json.dumps(dict(rectangles=stats[0],physical_phase_pair=stats[1],alternating_shell=stats[0]-stats[1],
        maximum_box_upper=str(stats[2]),all_real_upper=str(M)),sort_keys=True))

if __name__=='__main__':
    main()
