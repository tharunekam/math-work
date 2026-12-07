"""Size-52 energy relaxation with exact endpoint and modulo-three constraints.

A feasible point is fractional. Infeasibility reported by a floating solver
requires an independently verified exact dual before excluding a finite set.
"""
import json
import sys
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'size52-ranks'))
sys.path.insert(0, str(ROOT / 'first-large'))
from exact import EQUALITIES, IntegerModel, N, read_json
from rank_rows import branch_data
from ModThree import class_values, projected_row
from ParityEnergyCuts import tag_row


class Matrix:
    def __init__(self):
        self.rows, self.cols, self.coeffs, self.rhs = [], [], [], []

    def add(self, terms, rhs, scale=1):
        row = len(self.rhs)
        for j, c in terms:
            if c:
                self.rows.append(row)
                self.cols.append(j)
                self.coeffs.append(c / scale)
        self.rhs.append(rhs / scale)

    def build(self, count):
        return coo_matrix((self.coeffs, (self.rows, self.cols)),
                          shape=(len(self.rhs), count)).tocsr()


def defect(r):
    return 6*r + 7*(r%2) - r*r


def build(refined, branch=None, project=False):
    k = 52
    prior = read_json(ROOT / 'size52-ranks' / 'certificate53.json.gz')
    known, excluded = [0,1], []
    if branch is not None:
        known = list(branch_data()[branch][0])
        excluded = sorted(set(range(known[-1]+1))-set(known))
    m = IntegerModel(k, known, excluded, prior['five'], prior['tables'])
    eq, ub = Matrix(), Matrix()
    tags = [tag for tag, _ in prior['dual']]
    tags.extend([[key] for key in ['card','mass','dmass','odd','m1','m2']])
    tags.extend(['one', s] for s in range(2*N+1))
    tags.extend(['parity', s] for s in range(0,2*N+1,2))
    tags.extend(['fixedsum', s] for s in range(2*N+1))
    tags.extend(['fixeddiff', h] for h in range(1, N+1))
    # Only signed tangents near the possible optimum need be present initially.
    # Missing tangents enlarge the feasible region; violated ones are added below.
    seen = set()
    for tag in tags:
        key = json.dumps(tag)
        if key in seen:
            continue
        seen.add(key)
        a,b,scale = m.row(tag)
        (eq if tag[0] in EQUALITIES else ub).add(a,b,scale)
    if not refined:
        return m,eq,ub,[]
    for typ in ['even_sum_energy','odd_sum_energy']:
        for q in range(-4,5):
            ub.add(*tag_row(m,[typ,q]))
    cert = read_json(ROOT / 'prefix-cutoff' / 'validation-prefix-defect.json')
    for end, val in [(o['end'], o['minimum']) for o in cert['optima']] + [(100,292)]:
        ub.add([(j,-defect(r)) for site in m.sites[:end+1] for j,r in site],-val)
    # The greatest 19 support sites lie above 100: max(T)>=164 and
    # its translate by T gives 52 distinct sums above 100.
    ub.add([(j,-defect(r)) for site in m.sites[101:] for j,r in site],-64)
    ub.add([(m.e[h],1) for h in range(1,N+1)],6764)
    if project:
        return m,eq,ub,[]

    # An actual set selects exactly one triple. Its convex hull couples all
    # memberships, folded sum fibers, and same-residue difference mass at once.
    triples = [(i,j,k-i-j) for i in range(k+1) for j in range(k-i+1)]
    start = len(m.bounds)
    ix = list(range(start,start+len(triples)))
    folded = [class_values(triple) for triple in triples]
    eq.add([(j,1) for j in ix],1)
    for t in (0,1):
        eq.add([(i,1) for i in range(t,N+1,3)]
               + [(j,-n[t]) for j,n in zip(ix,triples)],0,k)
        eq.add([(j,r) for site in m.sites[t::3] for j,r in site]
               + [(j,-s[t]) for j,(s,_) in zip(ix,folded)],0,k*k)
    eq.add([(m.d[h],2) for h in range(3,N+1,3)]
           + [(j,-d) for j,(_,d) in zip(ix,folded)],-k,k*k)
    return m,eq,ub,[(0,1)]*len(triples)


def residue_cut(m, values):
    k=m.k
    units=np.array([k,k,k*k,k*k,k*k])
    triples=[(i,j,k-i-j) for i in range(k+1) for j in range(k-i+1)]
    vertices=[]
    for triple in triples:
        sums,d=class_values(triple)
        vertices.append([*triple[:2],*sums[:2],d])
    target=[sum(values[a] for a in range(t,N+1,3)) for t in (0,1)]
    target.extend(sum(values[j]*r for site in m.sites[t::3] for j,r in site) for t in (0,1))
    target.append(k+2*sum(values[m.d[h]] for h in range(3,N+1,3)))
    # A separating direction may be approximate. Every emitted support bound
    # is recomputed using exact integers over the full simplex of occupancies.
    facets=np.column_stack([np.array(vertices)/units,-np.ones(len(triples))])
    sep=linprog(np.r_[-np.array(target)/units,1.0],A_ub=facets,b_ub=np.zeros(len(triples)),
                bounds=[(-1,1)]*5+[(None,None)],method='highs-ds',options={'threads':1})
    if not sep.success or sep.fun > -1e-7:
        return None
    c=np.rint(1000000*k*k*sep.x[:5]/units).astype(int).tolist()
    terms,rhs=projected_row(m,(c[0],c[1],0),(c[2],c[3],0),c[4])
    scale=max(1,*map(abs,c))
    if sum(a*values[i] for i,a in terms)-rhs <= 1e-6*scale:
        return None
    return terms,rhs,scale


def run(rounds, refined=True, branch=None, project=False):
    m,eq,ub,extra=build(refined,branch,project)
    bounds=m.bounds+extra
    count=len(bounds)
    obj=np.array(m.objective+[0]*len(extra))
    Aeq=eq.build(count)
    seen=set()
    for iteration in range(rounds+1):
        result=linprog(obj,A_eq=Aeq,b_eq=eq.rhs,A_ub=ub.build(count),b_ub=ub.rhs,
                       bounds=bounds,method='highs-ds',options={'time_limit':90,'threads':1})
        row=dict(refined=refined,project=project,branch=branch,iteration=iteration,status=result.status,equalities=len(eq.rhs),
                 inequalities=len(ub.rhs),variables=count)
        if not result.success:
            print(json.dumps(dict(row,message=result.message)),flush=True)
            break
        row['floating_energy_gap_upper']=round(-result.fun-m.k**2,7)
        violations=[]
        for h in range(1,N+1):
            i=int(np.floor(result.x[m.d[h]]+1e-8))
            if (2*i+1)*result.x[m.d[h]]-i*(i+1)>result.x[m.e[h]]+1e-7 and (h,i) not in seen:
                violations.append((h,i))
        cut=residue_cut(m,result.x) if project and refined else None
        print(json.dumps(dict(row,new_square_tangents=len(violations),new_residue_cut=cut is not None)),flush=True)
        if not violations and cut is None:
            break
        if cut is not None:
            ub.add(*cut)
        for h,i in violations:
            ub.add(*m.row(['quad',h,i]))
            seen.add((h,i))


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('rounds',nargs='?',type=int,default=8)
    parser.add_argument('--baseline',action='store_true')
    parser.add_argument('--branch',type=int,choices=range(17))
    parser.add_argument('--project',action='store_true')
    args=parser.parse_args()
    run(args.rounds,not args.baseline,args.branch,args.project)
