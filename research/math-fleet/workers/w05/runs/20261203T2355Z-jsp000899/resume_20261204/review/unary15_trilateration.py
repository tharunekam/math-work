"""Exact circle localization for one residual (6,7) word. No floating point."""
from itertools import combinations
from pathlib import Path
import sys
import sympy as S
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'matching_rigidity'))
from thirteen_multi_algebra import rows, graph, angular_coordinates, model, unary, x
from thirteen_two_eleven import hall
from thirteen_cross_gram import conditions
from thirteen_multi_geometry import chord

def main():
    A,B=(9,3,10,4,11,5,12),(0,6,1,7,2,8)
    target=[q for q in rows('thirteen_six_seven_ranks.txt')
            if q[0]==(0,1,2,3) and q[1]==(0,3) and ''.join(map(str,q[2]))=='2202202202220']
    assert len(target)==1
    J,K,b,r,size=target[0];assert size==(6,7)
    edges,ns,*_=graph(J,K)
    for P in [A,B]:
        assert {tuple(sorted(e)) for e in zip(P,P[1:])}<=edges
        assert len(ns[P[0]])==len(ns[P[-1]])==1
        assert all(len(ns[v])==2 for v in P[1:-1])
        assert len({(v-u)%13<(w-u)%13 for u,v,w in zip(P,P[1:],P[2:])})==1
    assert set(b)=={0,2}
    raw=angular_coordinates(J,K,b)
    (G,)=unary(model(r,raw)+hall(r,raw)+conditions(r,raw,1))
    # The Cayley substitution sends the physical turn alpha to exp(i alpha).
    t=S.symbols('t');f=S.Poly(S.cyclotomic_poly(30,t),t)
    C=S.Poly(sum(c*(1+S.I*x)**k*(1-S.I*x)**(8-k) for (k,),c in f.terms()).expand(),x,domain=S.QQ)
    eligible=[p.monic() for p,e in G.factor_list()[1] if p.count_roots(0,S.Rational(1,5))]
    assert eligible==[C.monic()] and C.count_roots(0,S.Rational(1,5))==1
    # Nine positive true angles sum to less than pi; the only primitive
    # thirtieth-root argument in (0,pi/9) is 2*pi/30. Therefore the circular
    # path step pi-alpha advances by 7 on a 15-grid, after reflection if needed.
    def separation(i,j):return min((i-j)%15,(j-i)%15)
    ranks_by_grid={}
    for P in [A,B]:
        for i,j in combinations(range(len(P)),2):
            h=separation(7*i,7*j);l,u=r[chord(P[i],P[j])]
            old=ranks_by_grid.get(h,(1,8))
            ranks_by_grid[h]=max(old[0],l),min(old[1],u)
    by_rank={l:h for h,(l,u) in ranks_by_grid.items() if l==u}
    assert by_rank=={2:1,3:2,4:3,6:5,7:6,8:7}
    a_exp={v:7*i%15 for i,v in enumerate(A)}
    known={6:3,1:10,7:2}
    for bsite,candidate in known.items():
        witnesses=[]
        for v,g in a_exp.items():
            l,u=r[chord(bsite,v)]
            if l==u and l in by_rank:
                assert separation(candidate,g)==by_rank[l]
                witnesses.append(v)
        assert len(witnesses)>=3
        print('site',bsite,'grid exponent',candidate,'anchor labels',witnesses)
    assert len(set(known.values()))==3
    print('unique physical turn: pi/15; both components have the same circumcircle')
if __name__=='__main__':main()
