"""The finite remaining unary word on the J=K=(0,3) hull."""
from collections import Counter, defaultdict
from itertools import product
import sympy as sp
from thirteen_multi_algebra import rows, angular_coordinates, model, unary, trigpoly, possible, x, graph
from thirteen_cross_gram import options, determinant

def run():
    survivors=[]
    counts=Counter()
    for J,K,b,r,sz in rows('thirteen_six_seven_ranks.txt'):
        if not (J==K==(0,3) and ''.join(map(str,b))=='2202202202220'):
            continue
        raw=angular_coordinates(J,K,b)
        groups=defaultdict(list)
        for t,g in raw.items():
            groups[tuple(sorted(g.items()))].append(t)
        sites=list(groups.values())
        choices=[range(max(r[t][0] for t in group),min(r[t][1] for t in group)+1) for group in sites]
        for ranks in product(*choices):
            rr=dict(r)
            for rank,group in zip(ranks,sites):
                for t in group:
                    rr[t]=rank,rank
            eqs=model(rr,raw)
            base=unary(eqs)
            if base==[]:
                counts['fixed']+=1
                continue
            f=base[0]
            for n,_,_,opts in options(rr,raw):
                if n>16:
                    break
                alternatives={determinant(s) for s in product(*opts)}
                if () in alternatives:
                    continue
                g=sp.Poly(1,x,domain=sp.QQ)
                for h in alternatives:
                    g*=trigpoly(h)
                f=f.gcd(g)
                if not possible(f,x):
                    break
            if not possible(f,x):
                counts['mixed']+=1
                continue
            assert not f.is_zero
            survivors.extend(g.monic() for g,k in f.factor_list()[1] if possible(g,x))
        _,ns,*_=graph(J,K)
        path=[9,3,10,4,11,5,12]
        assert all(v in ns[u] for u,v in zip(path,path[1:]))
        assert all(len(ns[i])==2 for i in path[1:-1])
        assert len({(v-u)%13<(w-u)%13 for u,v,w in zip(path,path[1:],path[2:])})==1
    expected=sp.Poly(sum((-1)**k*sp.binomial(13,2*k)*x**(2*k) for k in range(7)),x,domain=sp.QQ)
    assert survivors==[expected.monic()]
    print('excluded assignments',dict(counts),'remaining abscissa factors',len(survivors))
    print('root condition',expected.as_expr())
if __name__=='__main__':
    run()
