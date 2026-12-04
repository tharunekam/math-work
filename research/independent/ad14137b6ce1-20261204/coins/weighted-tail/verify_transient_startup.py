"""Exact corollary of the finite transient and weighted endpoint argument."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
from verify_weighted_tail import tail_linear

HERE=Path(__file__).resolve().parent


def main():
    raw=json.loads((HERE/'transient-pressure-receipt.json').read_text())
    for name,hash_value in raw['input_sha256'].items():
        assert hashlib.sha256((HERE.parent/name).read_bytes()).hexdigest()==hash_value
    row=next(r for r in raw['rows'] if r['minimum_width']==1024)
    coefficient=sum(F(p['contribution']) for p in row['intervals'])
    assert coefficient==F(row['prefactor']) and coefficient<24
    assert 24**5<1<<23
    t=F(10,61);a=F(21901,100000);b0=F(260881,100000)
    r=F(3567,1000);kap=F(601,1000);H=328
    assert a*F(14,3)*H+b0*(H-1)+1>1024
    coef=(1-a)*F(14,3)-(b0+1)
    assert coef>0 and coef*H+b0-4>=0
    assert 5*H//36-25>=1 and (1-F(5,36))*H+27>=8
    s1=F(1,2)*(1/(1-t)+F(1,256)/(1+t))
    assert s1<F(3,5)
    es=(r+1)*a-1;eh=(r+1)*b0-12
    rate=eh+F(64,7)*es+kap*F(5,36)
    constant=F(83,5)+2-(r+1)*b0+2*(r-1)-25*kap
    assert es>0 and rate<0 and constant<F(-16,5)
    assert F(257,256)/(1-t*t)<F(9,8) and 9**5<2*8**5
    first=sum(F(5*(H+j),1<<((5*(H+j))//36-25)) for j in range(36))
    increment=sum(F(180,1<<((5*(H+j))//36-25)) for j in range(36))
    window=first*F(32,31)+increment*F(32,31**2)
    pressure_other=F(5,2)*tail_linear(H,F(1,2))+10*tail_linear(H,F(1,8))
    H0=324
    dense_e=F(16896,1<<(H0//6))+16*(1<<((H0+7)//8))*F(27,32)**H0+F(2,1<<(H0//8))+F(2,1<<(2*H0))
    dense=(32*H0+480)*dense_e
    assert dense<F(1,10**6)
    total=window+pressure_other+dense
    assert total<F(18,1000) and total+F(98,100)<1
    names=['TRANSIENT_STARTUP.md','transient_pressure.py','transient-pressure-receipt.json','verify_transient_startup.py']
    report={'scope':'conditional finite startup through height 327 using a certified pressure transient',
            'root_solved':False,'lean_certificate':False,'finite_base_complete':False,
            'required_finite_heights_through':H-1,'pressure_coefficient':str(coefficient),
            'minimum_pressure_width':1024,'second_exponent_rate':str(rate),
            'second_exponent_constant':str(constant),'pressure_window_sum':str(window),
            'pressure_other_sum':str(pressure_other),'dense_sum':str(dense),
            'all_high_stage_sum':str(total),'all_high_stage_sum_decimal':float(total),
            'input_sha256':{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in names}}
    (HERE/'transient-startup-receipt.json').write_text(json.dumps(report,indent=2)+'\n')
    print('coefficient',float(coefficient),'high-stage sum',float(total),'finite base through',H-1)


if __name__=='__main__':main()
