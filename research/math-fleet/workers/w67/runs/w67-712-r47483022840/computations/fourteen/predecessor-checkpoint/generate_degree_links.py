"""Generate exact branch/Farkas witnesses for a tetrahedron-free link with degree cuts.

Indices are lexicographic old pairs and bit one denotes an absent pair in the
linear certificates. Every emitted leaf is independently checked over integers.
"""
import argparse, collections, fractions, itertools, json, math, sys, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
warnings.filterwarnings("ignore", category=OptimizeWarning)

def generate(n, base, goal, listed=(), limit=60000, progress=None, pair_cap=None):
    pairs=list(itertools.combinations(range(n),2)); triples=list(itertools.combinations(range(n),3))
    old=[e for i,e in enumerate(triples) if (base>>i)&1]
    N=len(pairs); need=goal-len(old); budget=N-need
    clauses=[[i for i,p in enumerate(pairs) if set(p)<=set(t)] for t in old]
    stars=[[i for i,p in enumerate(pairs) if v in p] for v in range(n)]
    lower=[max(0,need-sum(v in t for t in old)) for v in range(n)]
    if pair_cap is not None:
        vertex_stars = stars[:]
        for a,b in pairs:
            # starUnion is concatenation in the registered proof. The shared
            # index occurs twice syntactically but the coefficient is Boolean.
            stars.append(vertex_stars[a] + vertex_stars[b])
            lower.append(max(0, goal-pair_cap-sum(a in t or b in t for t in old)))
    allclauses=clauses+[[i for i in range(N) if (m>>i)&1] for m in listed]
    def row(c,values): return [c]+list(values)
    rows=[row(-1,(int(i in q) for i in range(N))) for q in allclauses]
    rows += [row(0,(int(i==j) for i in range(N))) for j in range(N)]
    rows += [row(1,(-int(i==j) for i in range(N))) for j in range(N)]
    rows += [row(budget,[-1]*N),row(-budget,[1]*N)]
    rows += [row(len(set(st))-lo,(-int(i in st) for i in range(N))) for st,lo in zip(stars,lower)]
    matrix=np.array(rows,dtype=float)
    # Bounds are handled natively for feasibility; the identical rows are
    # present in the finite context so their dual weights may be certified.
    keep=list(range(len(allclauses)))+list(range(len(allclauses)+2*N,len(rows)))
    fixedA=-matrix[keep,1:]; fixedB=matrix[keep,0]
    opts={'threads':1}
    objective=np.array([((i*314159+2718)%997)/997 for i in range(N)])
    decisions=[]; visited=0
    def farkas(path):
        context=[row(-val,((2*val-1)*int(i==j) for i in range(N))) for j,val in path]+rows
        aq=np.array(context,dtype=float).T
        rhs=np.zeros(N+1);rhs[0]=-1
        ret=linprog(np.ones(len(context)),A_eq=aq,b_eq=rhs,bounds=(0,None),method='highs-ds',options=opts)
        if not ret.success: raise RuntimeError('Unable to certify infeasible LP: '+ret.message)
        ws=[fractions.Fraction(float(v)).limit_denominator(1000000) for v in ret.x]
        d=math.lcm(*(w.denominator for w in ws))
        terms=[(j,int(w*d)) for j,w in enumerate(ws) if w]
        def proves(terms):
            if not terms or any(w<=0 for _,w in terms): return False
            return all(sum(context[j][i]*w for j,w in terms)==0 for i in range(1,N+1)) and sum(context[j][0]*w for j,w in terms)<0
        if not proves(terms):
            # A basic floating solution selects the support. Reconstruct the
            # normalized dependence over the rationals before taking integers.
            import sympy
            support=[j for j,x in enumerate(ret.x) if x>1e-9]
            A=sympy.Matrix([[context[j][i] for j in support] for i in range(N+1)])
            rhs=sympy.Matrix([-1]+[0]*N)
            coeff,free=A.gauss_jordan_solve(rhs)
            if list(free): raise ArithmeticError("dependent dual support")
            d=math.lcm(*(int(sympy.denom(w)) for w in coeff))
            terms=[(j,int(w*d)) for j,w in zip(support,coeff) if w]
        if not proves(terms): raise ArithmeticError("incorrect exact Farkas combination")
        return terms
    def rec(bounds,path):
        nonlocal visited
        visited+=1
        if visited>limit:raise RuntimeError('node budget exhausted')
        if progress and visited%2000==0: progress(visited)
        lp=linprog(objective,A_ub=fixedA,b_ub=fixedB,bounds=bounds,method='highs-ds',options=opts)
        if lp.status==2:
            out={'leaf':farkas(path)}
        elif lp.success:
            fractional=[(min(x,1-x),i) for i,x in enumerate(lp.x) if 1e-7<x<1-1e-7]
            if not fractional: raise RuntimeError('Feasible unlisted binary link!')
            _,j=max(fractional)
            children=[]
            for val in (0,1):
                b2=bounds.copy();b2[j]=(val,val)
                children.append(rec(b2,[(j,val)]+path))
            out={'split':[j,*children]}
        else:raise RuntimeError(lp.message)
        decisions.append(out);return len(decisions)-1
    rec([(0,1)]*N,[])
    return {'n':n,'base':str(base),'goal':goal,'size':N,'budget':budget,'need':need,
            'old_count':len(old),'clauses':clauses,'stars':stars,'lower':lower,
            'listed':[str(m) for m in listed],'nodes':decisions,'pair_cap':pair_cap}

if __name__=='__main__':
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('base',type=int)
    p.add_argument('target',type=int);p.add_argument('output',type=Path)
    p.add_argument('--node-limit',type=int,default=60000)
    p.add_argument('--pair-cap',type=int)
    a=p.parse_args();o=generate(a.n,a.base,a.target,limit=a.node_limit,pair_cap=a.pair_cap)
    a.output.write_text(json.dumps(o,separators=(',',':'))+'\n')
