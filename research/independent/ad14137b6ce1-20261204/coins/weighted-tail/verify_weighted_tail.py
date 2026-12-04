"""Exact rational replay of weighted endpoint moments and the 432 startup."""
from fractions import Fraction as F
from pathlib import Path
import hashlib, json

HERE=Path(__file__).resolve().parent


def endpoint_check(t,c,w,l):
    R=1<<(w-l); G=(1+t)**w
    weights=[t**i.bit_count() for i in range(1<<w)]
    prefixes=[F(0)]
    for x in weights:prefixes.append(prefixes[-1]+x)
    def block(x,y,power):
        return sum(max(x*(G-prefixes[j<<l])+y*prefixes[j<<l],
                       x*(G-prefixes[(j+1)<<l])+y*prefixes[(j+1)<<l])**power
                   for j in range(R))
    edge1=block(F(0),F(1),1); edge2=block(F(0),F(1),2)
    base1=base2=F(0)
    for q in range(1<<c):
        old=t**q.bit_count()
        new=t**((q+1).bit_count() if q+1<1<<c else 1)
        base1+=block(old,new,1);base2+=block(old,new,2)
    actual1=edge1+base1/(1-t)
    actual2=edge2+base2/(1-t*t)
    first=(1+t)**(w+c)*(F(R,1-t)+1/(1+t))
    A=(1+t*t)**c/(1-t*t);J=(1+t*t)**(c-1)
    second=G*G*(R*A+J)
    assert actual1==first
    assert actual2<=second


def tail_linear(H,q):
    return q**H*(F(H,1-q)+q/(1-q)**2)


def main():
    t=F(10,61);a=F(21901,100000);b0=F(260881,100000)
    r=F(3567,1000);kap=F(601,1000);H=432
    assert 71**100000 <= 61**100000*(1<<21901)
    assert 61**100000 <= 10**100000*(1<<260881)
    assert 237**1000 < 20**1000*(1<<3567)
    assert 7642**1000 <= 5041**1000*(1<<601)
    coef=(1-a)*F(14,3)-(b0+1)
    assert coef>0 and coef*H+b0-4>=0 # l<=s-h-2
    assert 5*H//36-39>=1
    # c <=5h/36-39 and l<=s-h-2 imply w-l>=h+2-c.
    assert (1-F(5,36))*H+41>=8
    s1=F(1,2)*(1/(1-t)+F(1,256)/(1+t))
    assert s1<F(3,5)
    es=(r+1)*a-1;eh=(r+1)*b0-12
    rate=eh+F(64,7)*es+kap*F(5,36)
    constant=27-(r+1)*b0+2*(r-1)-39*kap
    assert es>0 and rate<0 and constant<F(-16,5)
    prefactor=F(257,256)/(1-t*t)
    assert prefactor<F(9,8) and 9**5<2*8**5
    assert F(1,8)<F(4,25)
    first=sum(F(5*(H+j),1<<((5*(H+j))//36-39)) for j in range(36))
    increment=sum(F(180,1<<((5*(H+j))//36-39)) for j in range(36))
    window=first*F(32,31)+increment*F(32,31**2)
    assert window<F(16,1000)
    pressure_other=F(5,2)*tail_linear(H,F(1,2))+10*tail_linear(H,F(1,8))
    assert pressure_other<F(1,10**100)
    dense_e=F(16896,1<<(H//6))+16*(1<<(H//8))*F(27,32)**H+F(2,1<<(H//8))+F(2,1<<(2*H))
    dense=(32*H+480)*dense_e
    assert dense<F(1,10**9)
    total=window+pressure_other+dense
    assert total<F(17,1000) and total+F(98,100)<1
    cases=0
    for t0 in (F(1,6),F(10,61),F(1,3),F(2,3)):
        for c in range(1,4):
            for w in range(2,7):
                for l in range(1,w+1):
                    endpoint_check(t0,c,w,l);cases+=1
    inputs=['WEIGHTED_TAIL.md','verify_weighted_tail.py']
    report={'scope':'conditional weighted-moment startup at height 432',
            'root_solved':False,'lean_certificate':False,'finite_base_complete':False,
            'required_finite_heights_through':H-1,'endpoint_moment_cases':cases,
            's1_fraction_bound':str(s1),'second_exponent_rate':str(rate),
            'second_exponent_constant':str(constant),'pressure_window_sum':str(window),
            'pressure_other_sum':str(pressure_other),'dense_sum':str(dense),
            'all_high_stage_sum':str(total),'all_high_stage_sum_decimal':float(total),
            'input_sha256':{f:hashlib.sha256((HERE/f).read_bytes()).hexdigest() for f in inputs}}
    (HERE/'weighted-tail-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print(cases,'weighted endpoint checks;', 'high-stage sum',float(total),'; finite base through',H-1)


if __name__=='__main__':main()
