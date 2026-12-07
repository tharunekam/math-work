"""Exact sharp circle for the first nonsquare rectangle, via positive moduli.

Usage: python rectangular_corner.py K [path-to-fast-products]
Uses the archived circle-family source from ../circle-family or local worktree.
"""
from pathlib import Path
import sys,subprocess,json
from fractions import Fraction as F
from math import comb,gcd
here=Path(__file__).resolve().parent
family=next(x for x in [here.parent/'circle-family',here.parent/'wastlund-circle-family'] if (x/'rank_circle_family.py').is_file())
sys.path.insert(0,str(family))
from rank_circle_family import offset,rank as k,degree as d
from rank_circle_certificate import val,taylor,binom_matrix
from independent_anchor_schur import numerator,schur
def run():
    v=offset()
    # V(k+1+M,k+N,u) in board dimensions: translate the first
    # offset variable by 1. The coefficients remain exact integers.
    a={(p,q):[sum(comb(i,p)*v[i,q][j] for i in range(p,d+1)) for j in range(d+1)]
         for p in range(d+1) for q in range(d+1)}
    def at(M,N):
        return [sum(row[j]*M**i*N**q for (i,q),row in a.items()) for j in range(d+1)]
    def prim(q):
        g=gcd(*q);return [x//g for x in q]
    p=prim(at(0,0))
    assert p==numerator(k,k+1,k)
    qa=prim(at(1,1));assert qa==numerator(k,k+2,k+1)
    l=F(1);assert val(p,l)>0
    for i in range(1,10001):
        h=F(10000+i,10000)
        if val(p,h)<0:break
        l=h
    else:raise ValueError('no bracket')
    dl,dh=l,h
    assert val(p,l)>0>val(p,h)
    dp=taylor([j*p[j] for j in range(1,d+1)],l)
    assert dp[0]+sum(abs(c)*(h-l)**i for i,c in enumerate(dp[1:],1))<0
    poles=sorted({F(k*(k+1-i)*(k-j),(k+1)*k*(k-i-j)) for i in range(k) for j in range(k-i)})
    assert all(x<l or h<x for x in poles)
    counts={name:schur(poly,rad) for name,poly,rad in [('corner_lower',p,l),('corner_upper',p,h),
                    ('anchor_lower',qa,l),('anchor_upper',qa,h)]}
    assert [w['interior'] for w in counts.values()]==[0,1,0,0]
    # Certify every coefficient in the full nonnegative offset quadrant.
    T=(1<<d)*sum(abs(x)*2**j for r in a.values() for j,x in enumerate(r))
    while 16*d*T*T*(h-l)>=1:
        mid=(h+l)/2
        if val(p,mid)>0:l=mid
        else:h=mid
    E=(d+1)**3
    Q=1<<(64*(((32*E*(T+1)).bit_length()+63)//64))
    ps=[l.numerator**j*l.denominator**(d-j) for j in range(d+1)]
    den=l.denominator**d
    c=[{key:sum(row[j]*poly[j]*ps[j] for j in range(d+1))*Q//den for key,poly in a.items()} for row in binom_matrix()]
    endmin=min(x for key,x in c[-1].items() if key!=(0,0))
    eps=2*d*T*T*(h-l)+2*T*F(E,Q)+F(E,Q)**2
    endpoint=d*T*(h-l)+F(1,Q)
    assert F(endmin,Q)>endpoint
    tot=sum(abs(x) for row in c for x in row.values());width=2*d+1
    bits=64*(((2*tot*tot+1).bit_length()+63)//64)
    if len(sys.argv)>2:
        payload=f'{d} {bits} '+' '.join(str(row[i,j]) for row in c for i in range(d+1) for j in range(d+1))
        mins=[int(x) for x in subprocess.run([str(Path(sys.argv[2]).resolve())],input=payload,text=True,check=True,capture_output=True).stdout.splitlines()]
    else:
        packed=[sum(x<<(bits*(i+width*j)) for (i,j),x in row.items()) for row in c]
        mins=[];half=1<<(bits-1);base=2*half
        for b in range(d):
            z=sum((-1)**(b+s)*packed[s]*packed[2*b-s] for s in range(max(0,2*b-d),min(d,2*b)+1));small=None
            for _ in range(width*width):
                x=(z+half)%base-half;z=(z-x)//base
                small=x if small is None else min(x,small)
            assert z==0;mins.append(small)
    assert len(mins)==d and all(F(x,Q*Q)>eps for x in mins)
    cert={'rank':k,'board_corner':[k+1,k],'off_corner_anchor':[k+2,k+1],'corner_polynomial':p,
          'rational_isolating_interval':[str(dl),str(dh)],'refined_bracket':[str(l),str(h)],
          'approximate_radius':float(l),'corner_normalized_denominator_poles':list(map(str,poles)),
          'strict_schur':counts,'coefficient_bound_T':str(T),'fixed_grid_denominator_Q':str(Q),
          'endpoint_minimum_times_Q':str(endmin),'endpoint_error_bound':str(endpoint),
          'angular_minima_times_Q_squared':list(map(str,mins)),'angular_error_bound':str(eps),
          'strict_angular_coefficients':d*width**2,'strict_endpoint_coefficients':(d+1)**2-1}
    (here/f'RECTANGULAR_CORNER_{k}.json').write_text(json.dumps(cert,indent=2)+'\n')
    print(k,float(l),d*width**2,(d+1)**2-1,'strict signs, four exact root counts',flush=True)
if __name__=='__main__':run()
