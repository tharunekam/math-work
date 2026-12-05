"""Unbounded classification on Petričević's (1,55,276) example."""
from math import prod,isqrt
from pathlib import Path
from sympy import factorint
from sympy.solvers.diophantine.diophantine import diop_DN
import json
from exact_log import quadratic_log,log_rational,ratio,add,sub,reduced_bound
root=Path(__file__).resolve().parent
def relation(a,d,f):
    D=prod(p for p,k in factorint(a*d*f).items() if k%2)
    N=a*d*(a-1)
    E,F=map(int,diop_DN(D,1)[0])
    assert E*E-D*F*F==1 and 2<E<10**13
    # Any positive norm-one unit works for the covering argument.
    V=isqrt(N*(E-1)//(2*D))
    seeds=[]
    for v in range(-V,V+1):
        h=N+D*v*v;u=isqrt(h)
        if u*u==h:seeds.append((u,v))
    assert seeds
    return dict(a=a,D=D,N=N,unit=[E,F],bound=V,seeds=seeds)
def main():
    z=next(r for r in json.loads((root/'integral-classes.json').read_text()) if r['t']==4)
    ds=[p['squarefree'] for p in z['classes']]
    out=[];pairs=0
    for d,f,g in ds:
        legs=[relation(55,d,f),relation(276,d,g)]
        l,r=legs
        L=quadratic_log(*l['unit'],l['D']);R=quadratic_log(*r['unit'],r['D'])
        tau=ratio(L,R);fixed=log_rational(276,55);table=[]
        for X in l['seeds']:
            a=add(fixed,quadratic_log(*X,l['D']))
            for Y in r['seeds']:
                mu=ratio(sub(a,quadratic_log(*Y,r['D'])),R)
                p,q,k=reduced_bound(tau,mu,10**50)
                table.append([p,q,k]);pairs+=1
        out.append(dict(squarefree=[d,f,g],legs=legs,certificates=table))
        print([d,f,g],len(l['seeds']),len(r['seeds']),len(table),flush=True)
    projected=json.loads((root/'pell-projection-4-1000.json').read_text())
    assert int(projected['bound'])==10**1000 and [x for x,y in projected['marks']]==[4,8,17,89,4870844]
    summary=dict(triple=[1,55,276],positive_inputs=[x for x,y in projected['marks']],log_certificate_pairs=pairs,upper_index_bound=10**50)
    (root/'global-t4-certificates.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    (root/'global-t4-summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)
if __name__=='__main__':main()
