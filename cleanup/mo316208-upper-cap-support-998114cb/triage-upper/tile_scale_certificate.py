"""Verify two exact additive restrictions on the short HH tile families."""
from hashlib import sha256
import json
from pathlib import Path
from port_filter import Q, fixed, fronts

BASE = Path(__file__).resolve().parent
SHAPES = {'T': (2,-3,-6), 'G': (1,-2,-3,-6), 'H': (-6,7,14,-21)}
QUARTET = [(22,25),(26,21),(28,19),(46,1)]
BASIC = [(19,23),(24,18),(27,15)]
ZERO = (0,0)


def multiply(x,y):
    a,b=x
    c,d=y
    return ((a*c-b*d)%7, (a*d+b*c-3*b*d)%7)


def norm(x):
    a,b=x
    return (a*a-3*a*b+b*b)%7


def weighted_difference(tails,heads,powers):
    return tuple((sum(powers[u%8][i] for u in heads)
                  -sum(powers[u%8][i] for u in tails))%7 for i in range(2))


def prove():
    powers=[(1,0)]
    for _ in range(8):
        powers.append(multiply(powers[-1],(0,1)))
    assert len(set(powers[:8]))==8 and powers[4]==(6,0) and powers[8]==(1,0)
    assert all(norm(x)==1 for x in powers)
    # Each row table gives the unshifted character gain of every possible scale modulo 8.
    rows={name:[weighted_difference([-k*j for j in shape],[k*j for j in shape],powers)
                for k in range(8)] for name,shape in SHAPES.items()}
    assert [[k for k,v in enumerate(row) if v!=ZERO] for row in rows.values()]==[
            [2,3,5,6],[2,6],[2,6]]
    lines=[]
    for p in range(4):
        line=[multiply(powers[p],(5*k%7,k%7)) for k in range(7)]
        # (5,1) has trace 2*5-3=0. All trace-zero elements are multiples.
        assert all(norm(el) in (0,1,2,4) for el in line)
        assert all(not ((set(line)&set(old))-{ZERO}) for old in lines)
        lines.append(line)
    controls=[]
    for C in range(66,162,4):
        (o,i),_=fronts(C)
        es=fixed(0)+QUARTET+BASIC
        oo={a for a,b in es if isinstance(a,int)}|{10}
        ii={b for a,b in es if isinstance(b,int)}
        # If some pins occupy frozen slots, control is recorded only at feasible widths.
        if not oo<=o or not ii<=i:
            continue
        gain=weighted_difference(o-oo,i-ii,powers)
        assert gain==({2:(1,2),6:(5,2)}[C%8])
        assert norm(gain)==6 and all(gain not in line for line in lines)
        packet=[(C-a,C-b) for a,b in Q]
        assert weighted_difference([a for a,b in packet],[b for a,b in packet],powers)==ZERO
        if C in (70,90,150):
            d1=(56-C)-(-56)
            d2=(-C*C+26*C+1124)-47*(-56)
            # Other rows consist of T and G, before subtracting the pinned T at p=21.
            # At the three displayed widths the unpinned formulas also force a further
            # nonunit tile: the number of even-scale Ts in the complete residual is odd.
            n3_parity=(C-22)%2
            n_odd_scale=d1//2%2
            n_odd_scale_odd_p=d2//4%2
            assert d1%2==0 and d2%4==0
            assert (n3_parity-n_odd_scale)%2==1
            assert n_odd_scale_odd_p==1 and (n_odd_scale-n_odd_scale_odd_p)%2==0
            controls.append(dict(C=C,character=gain,norm=norm(gain),
                even_scale_T_count_mod2=(n3_parity-n_odd_scale)%2,
                odd_scale_T_at_odd_p_mod2=n_odd_scale_odd_p,
                odd_scale_T_at_even_p_mod2=(n_odd_scale-n_odd_scale_odd_p)%2))
    assert len(controls)==3
    return dict(modulus='a^2+3a+1 over F7',powers=powers[:8],rows=rows,lines=lines,
                controls=controls,pins={name:sha256((BASE/name).read_bytes()).hexdigest()
                for name in ['port_filter.py','physical-reductions.json','tile-moments.json']})


if __name__=='__main__':
    print(json.dumps(prove(),sort_keys=True))
