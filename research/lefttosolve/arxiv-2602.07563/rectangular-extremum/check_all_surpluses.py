"""Exact finite closure of the analytic inequalities in ALL_SURPLUS_UNIQUENESS.md."""
from fractions import Fraction as F
from pathlib import Path
import json


def detailed(K,a,t):
    m=K+a+1
    x1=F(a,K); x=x1+F(K+a,K*(K-1))*t
    beta=F(2)/(x*(x+2))
    H=range(2,K+1)
    def c(s): return s*a-x*(K+1-s)
    S=sum(F(s*(m-s)**2,m-1)*(x+1)/((x+s)*c(s)*(c(s)+x+s)) for s in H)
    pointloss=sum((K+1-s)*(x-x1)/c(s) for s in H)
    p=x*(m-1)/(m*(1+x))
    mean=K*p/(1-(1-p)**K)
    terminal=F(K,m-1)*(K/mean-1)
    derivative=1/(x-x1)+terminal-max(F(0),S-beta)*mean
    return S/beta,pointloss,derivative/K


def main():
    total=0;extra=[];worst=F(0)
    for a in range(2,16):
        for K in range(a+1,1602):
            total+=1
            z=F(2*a+1,2*(K-1))
            upper=F(5,6)*F((2*a+1)*(K+a),(K-1)*(2*a-1)*(a+1))*(1+z)*(2+z)
            if upper<1:continue
            ratio,loss,_=detailed(K,a,F(1,2))
            assert min(ratio,loss)<1,(K,a)
            extra.append([K,a])
            worst=max(worst,min(ratio,loss))
    lower=100
    for K in range(2,100):
        t=F(3,5) if K>=4 else F(2,3)
        ratio,loss,d=detailed(K,1,t)
        assert d>0 or loss<1,(K,d,loss)
        if loss>=1:lower=min(lower,d)
        x=F(1,K)+F(K+1,K*(K-1))*t
        w=(K-1)*x/(x+2)+x*(K+1)/(K+2+x)
        assert t*w>=1-t
    # Bound sum for the large-K surplus-one comparison by 10 terms and an integral.
    G=sum(1/((j-F(3,5))*(2*j+F(2,5))) for j in range(1,11))
    G+=F(1,2*(10-F(3,5)))
    assert G<F(143,100)
    out={'small_a_K_test_pairs':total,'additional_exact_sum_pairs':extra,
         'worst_min_ratio_below_one':str(worst),'surplus_one_extra_K':[2,99],
         'surplus_one_positive_derivative_over_K_lower_floor_hundredths':(100*lower).__floor__(),
         'infinite_series_rational_upper':str(G)}
    Path(__file__).with_name('ALL_SURPLUS_RECEIPT.json').write_text(json.dumps(out,indent=2)+'\n')
    print(total,len(extra),float(worst),float(lower),float(G))


if __name__=='__main__':main()
