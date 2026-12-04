"""Propagate consequences of a local reciprocal sum at each prime-power divisor."""
from collections import defaultdict
from itertools import product
from direct_cap import prime_powers


def strengthen(model, weights, scale, arcs):
    by_jump=defaultdict(dict)
    for (a,b),weight in weights.items():
        by_jump[abs(b-a)][1 if b>a else -1]=arcs[a,b]
    signs={}
    for jump,selectors in by_jump.items():
        if len(selectors)==1:
            sg,flag=next(iter(selectors.items()));signs[jump]=sg*flag
        else:
            signs[jump]=model.new_int_var(-1,1,'');model.add(signs[jump]==selectors[1]-selectors[-1])
    count=sum(arcs[e] for e in weights);used=model.new_bool_var('');model.add(count>=3*used);model.add(count<=len(by_jump)*used)
    for maximal in prime_powers(scale):
        prime=next(n for n in range(2,maximal+1) if maximal%n==0)
        q=prime
        while q<=maximal:
            active=[d for d in by_jump if (scale//d)%q]
            if q==2:
                flags=[flag for d in active for flag in by_jump[d].values()];model.add_bool_xor([*flags,1]);q*=prime;continue
            if len(active)<=6:
                domains=[[0,*sorted(by_jump[d])] for d in active]
                valid=[row for row in product(*domains) if sum(sg*(scale//d) for sg,d in zip(row,active))%q==0]
                model.add_allowed_assignments([signs[d] for d in active],valid)
            else:
                coeffs=[((scale//d)+q//2)%q-q//2 for d in active]
                bound=sum(abs(w) for w in coeffs)//q
                model.add(sum(w*signs[d] for d,w in zip(active,coeffs))==q*model.new_int_var(-bound,bound,''))
            q*=prime
