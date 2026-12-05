"""Compute congruences of whole accepted centered-line words before square testing."""
from collections import deque
from fractions import Fraction
from math import gcd
from centered_lines import graph


def prepare(u,v):
    starts,edges,ends=graph(u,v)
    q=v*v
    base={s:(-s[1]*pow(u*u,-1,q))%q for s in edges}
    transitions={s:[(t,(10*base[s]+t[0]-base[t])//q) for t in edges[s]] for s in edges}
    for s in edges:
        for t,c in transitions[s]:assert q*c==10*base[s]+t[0]-base[t]
    seed=[(s,(s[0]-base[s])//q) for s in starts]
    goal={s:(8*base[s]+1)//q for s in ends}
    assert all(g*q==8*base[s]+1 for s,g in goal.items())
    return seed,transitions,goal


def word_square_modulo(data,modulus):
    starts,edges,ends=data
    squares={x*x%modulus for x in range(modulus)}
    todo=deque((s,x%modulus) for s,x in starts);seen=set()
    while todo:
        s,h=todo.popleft()
        if (s,h) in seen:continue
        seen.add((s,h))
        if s in ends and (8*h+ends[s])%modulus in squares:return True
        todo.extend((t,(10*h+c)%modulus) for t,c in edges[s])
    return False


if __name__=='__main__':
    from sympy import primerange
    import sys
    for x in sys.argv[1:]:
        r=Fraction(x);data=prepare(r.numerator,r.denominator)
        for m in list(primerange(2,500))+[4,8,16,9,25,27,49,81,121,125,169,243,289,343,361,625]:
            if not word_square_modulo(data,m):
                print(x,'incompatible modulus',m,flush=True);break
        else:print(x,'passes each tested modulus individually',flush=True)
