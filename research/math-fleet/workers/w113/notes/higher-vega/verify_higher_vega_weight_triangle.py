"""Exact scalar identities and literal half policies on the higher-Vega weight triangle."""
from fractions import Fraction as F
import json


def controls(i,a,b,d):
    P=(3*i-1)*a+(9*i-7)*d
    c=a+3*d; h=b+(3*i-2)*d; l=b+(3*i-3)*d; x=b+d
    T=P+8*b+(18*i-12)*d
    r=F((i-1)*a+(9*i-7)*d,2)
    match=h*F((i-1)*a+4*b+(9*i-7)*d,2)
    curve=x*x+2*l*x+r*r/2+(c/2-2*d)*r+c*c/8
    parity=c*c*i*i/8-(i-1)*c*d+h*P/2
    return T,(match,curve,parity)


def switch(i,a,d):
    return F((3*i-1)*a,6)+F((3*i-2)*d,12)


def coefficient_row(kind, high):
    def at(i,a,d,v):
        a,d,v=map(F,(a,d,v))
        b=(switch(i,a,d) if high else 0)+v
        T,U=controls(i,a,b,d)
        return 288*(T*T-51*U[kind])
    terms=[]
    for i in (3,4,5):
        A,D,V=at(i,1,0,0),at(i,0,1,0),at(i,0,0,1)
        row=[A,at(i,1,1,0)-A-D,D]
        if kind==2:row.extend([at(i,1,0,1)-A-V,at(i,0,1,1)-D-V,V])
        terms.append(row)
    result=[]
    for C,P,Q in zip(*terms):
        second=(Q-2*P+C)/2
        row=[C,P-C-second,second]
        assert all(x.denominator==1 and x>=0 for x in row)
        result.append([int(x) for x in row])
    assert result[0][0]>0 and result[2][0]>0
    if kind==2:assert result[-1][0]>0
    return result


def physical(i,a,b,d):
    a,b,d=map(F,(a,b,d))
    n=3*i-1;h=b+(3*i-2)*d;l=b+(3*i-3)*d;x=b+d
    w=[a+(1 if v in (0,2*i-1) else 3)*d for v in range(n)]
    w.extend([h,h,l,h,h,l,x,x])
    T,U=controls(i,a,b,d)
    assert sum(w)==T>0
    sel=[F(0)]*len(w);mass=T/2
    def take(v):
        nonlocal mass
        sel[v]=min(w[v],mass);mass-=sel[v]
    if b>=switch(i,a,d):
        kind=2
        for j in (0,2,4,7):take(n+j)
        for j in range(2*i):take(j)
    elif (i-1)*a<=(3*i-5)*d:
        kind=0
        for j in range(i,2*i):take(j)
        for j in (0,3,2,5):take(n+j)
    else:
        kind=1
        for j in (2,5,6,7):take(n+j)
        for j in range(2*i):take(j)
    assert mass==0 and sum(sel)==T/2 and all(0<=s<=v for s,v in zip(sel,w))
    cost=0
    for v in range(n):
        for u in range(v+i,min(n,v+2*i)):
            cost+=sel[u]*sel[v]
        cost+=sel[v]*(sel[n+v//i]+sel[n+3+v//i])
    for j in range(6):
        cost+=sel[n+j]*(sel[n+(j+1)%6]+sel[n+6+j%2])
    cost+=sel[n+6]*sel[n+7]
    assert cost<=U[kind] and 51*U[kind]<T*T,(i,a,b,d,kind,cost,U[kind])
    return kind


def main():
    table={}
    for name,kind,high in [("matching_zero",0,False),("matching_switch",0,True),
        ("interval_zero",1,False),("interval_switch",1,True),("parity_above_switch",2,True)]:
        table[name]=coefficient_row(kind,high)
    counts=[0,0,0]
    for i in (3,4,5,7,12,19,32):
        for a,d in [(0,0),(0,3),(3,0),(1,1),(7,1),(1,8),(3*i-5,i-1)]:
            b0=switch(i,a,d)
            for b in {F(0),F(1),F(17),b0/2,b0,2*b0}:
                if a+b+d:counts[physical(i,a,b,d)]+=1
    assert all(counts)
    print(json.dumps({"degree_bounds":{"index_offset":2,"homogeneous_weight_degree":2},
        "clear_denominators":288,"nonnegative_coefficient_rows":table,
        "literal_policy_checks":dict(zip(("matching","interval","parity"),counts))},sort_keys=True))

if __name__=="__main__":main()
