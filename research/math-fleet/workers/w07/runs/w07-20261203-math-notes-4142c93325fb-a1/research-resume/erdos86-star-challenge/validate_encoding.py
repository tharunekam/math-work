"""Pin concrete square-free graphs and compare SMT star optimality with exhaustive direct tests."""
from itertools import combinations
from random import Random
from screen_glues import edge_bit,star_outcomes
from search_star_smt import formula,z3_context


def square_free(g):
    n=len(g)
    for i,j in combinations(range(n),2):
        for v in range(1<<n):
            if v&((1<<i)|(1<<j))==0:
                if all(g[d]&edge_bit(w,d) for d,w in [(i,v),(i,v^(1<<j)),(j,v),(j,v^(1<<i))]):return False
    return True


examples={4:(0xe7,0x7e,0xbd,0xe7),5:(0x9d1d,0xb77b,0x9e6d,0xb6f9,0xfc49),
          6:(0x699795bd,0x6bb597db,0x69969ebd,0x69fe967e,0xf79e7e69,0xfff681e9)}
rng=Random(42003)
for n,g in examples.items():
    s,names=formula(n,0,5000,no_opposites=False,require_positive=False);q=z3_context();q(s)
    sat=unsat=0
    for k in range(16):
        h=list(g)
        if k:
            for _ in range(1+(k%5)):
                d=rng.randrange(n);t=rng.randrange(1<<(n-1));h[d]^=1<<t
        expected=square_free(h) and all(x[2:4]==(0,0) for x in star_outcomes(h))
        constraints=[]
        for v in range(1<<n):
            for d in range(n):
                if(v>>d)&1:continue
                b=f'e{v}_{d}';constraints.append(f'(assert {b if h[d]&edge_bit(v,d) else "(not "+b+")"})')
        observed=q('(push)\n'+'\n'.join(constraints)+'\n(check-sat)\n(pop)')
        assert observed==('sat' if expected else 'unsat'),(n,k,observed,expected)
        if expected:sat+=1
        else:unsat+=1
    print(n,'vertices',1<<n,'pinned graphs matched',sat,'star-stable and',unsat,'rejected')
