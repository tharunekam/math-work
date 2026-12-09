"""Targeted exact spectral-trace audit using the original triangular array."""
from fractions import Fraction as Q
import json


def traces(k,m,n,order):
    R=Q(m*n,k)
    rows={(0,0):[Q(1)]+[Q(0)]*order}
    zero=[Q(0)]*(order+1)
    poles=[]
    for i in range(1,k+1):
        h=n-k+i
        for j in range(i+1):
            a=rows.get((i-1,j),zero)
            b=rows.get((i-1,j-1),zero)
            left=rows.get((i,j-1),zero)
            values=[]
            for r in range(order+1):
                if i==j:
                    value=b[r]+(R/h)*left[r-1] if r else b[0]
                else:
                    value=a[r]/(m-j)+b[r]
                    if r:value+=(R/h)*(Q(i-j,m-j)*values[r-1]+(i-j+1)*left[r-1])
                values.append(value)
            rows[i,j]=values
            if j<i:poles.append(R*Q(i-j,(m-j)*h))
    f=rows[k,k];assert f[0]==1
    logs=[Q(0)]*(order+1)
    out=[]
    for r in range(1,order+1):
        logs[r]=f[r]-sum(Q(j,r)*logs[j]*f[r-j] for j in range(1,r))
        out.append(sum(a**r for a in poles)-r*logs[r])
    return out


def main():
    import sympy as s
    from minimal_quotient import build
    guards=[]
    for k,m,n in [(3,4,5),(4,4,4)]:
        got=traces(k,m,n,6);C=build(k,m,n)['C']
        assert all(s.Rational(q.numerator,q.denominator)==s.trace(C**r) for r,q in enumerate(got,1))
        guards.append({'case':[k,m,n],'orders':6,'comparison':'exact equality to independent quotient power traces'})
    k=m=n=20;order=20;D=k*(k-1)//2
    t=traces(k,m,n,order)
    checks=[]
    for r in range(1,order+1):
        for power in range(2,5):
            if r*power<=order:
                gap=D**(power-1)*t[r*power-1]-t[r-1]**power
                checks.append({'r':r,'power':power,'satisfied':gap>=0})
    assert all(x['satisfied'] for x in checks)
    result={'scope':'One targeted exact balanced k=20 audit, not a uniform theorem or evidence of a nonnegative similarity.','parameters':{'k':k,'m':m,'n':n},'quotient_dimension':D,'maximum_order':order,'implementation_guards':guards,'traces':[{'order':r,'numerator':str(q.numerator),'denominator':str(q.denominator),'sign':1 if q>0 else -1 if q<0 else 0} for r,q in enumerate(t,1)],'negative_trace_count':sum(q<0 for q in t),'jll_tests':checks,'jll_violations':sum(not x['satisfied'] for x in checks),'all_k_nonnegative_realization_proved':False,'all_k_spectral_bound_proved':False}
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
