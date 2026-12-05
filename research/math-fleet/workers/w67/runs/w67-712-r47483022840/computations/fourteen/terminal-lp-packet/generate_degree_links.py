"""Generate exact branch/Farkas witnesses for a tetrahedron-free link with degree cuts.

Indices are lexicographic old pairs and bit one denotes an absent pair in the
linear certificates. Every emitted leaf is independently checked over integers.
"""
import argparse, collections, fractions, itertools, json, math, sys, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
warnings.filterwarnings("ignore", category=OptimizeWarning)

def generate(n, base, goal, listed=(), limit=60000, progress=None):
    pairs=list(itertools.combinations(range(n),2)); triples=list(itertools.combinations(range(n),3))
    old=[e for i,e in enumerate(triples) if (base>>i)&1]
    N=len(pairs); need=goal-len(old); budget=N-need
    clauses=[[i for i,p in enumerate(pairs) if set(p)<=set(t)] for t in old]
    stars=[[i for i,p in enumerate(pairs) if v in p] for v in range(n)]
    lower=[max(0,need-sum(v in t for t in old)) for v in range(n)]
    allclauses=clauses+[[i for i in range(N) if (m>>i)&1] for m in listed]
    def row(c,values): return [c]+list(values)
    rows=[row(-1,(int(i in q) for i in range(N))) for q in allclauses]
    rows += [row(0,(int(i==j) for i in range(N))) for j in range(N)]
    rows += [row(1,(-int(i==j) for i in range(N))) for j in range(N)]
    rows += [row(budget,[-1]*N),row(-budget,[1]*N)]
    rows += [row(len(st)-lo,(-int(i in st) for i in range(N))) for st,lo in zip(stars,lower)]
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
        assert all(w>0 for _,w in terms)
        zero=[sum(context[j][i]*w for j,w in terms) for i in range(N+1)]
        assert zero[0]<0 and not any(zero[1:]), (zero,terms)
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
            'listed':[str(m) for m in listed],'nodes':decisions}

if __name__=='__main__':
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument('n',type=int);p.add_argument('base',type=int)
    p.add_argument('target',type=int);p.add_argument('output',type=Path)
    p.add_argument('--node-limit',type=int,default=60000)
    a=p.parse_args();o=generate(a.n,a.base,a.target,limit=a.node_limit)
    a.output.write_text(json.dumps(o,separators=(',',':'))+'\n')
