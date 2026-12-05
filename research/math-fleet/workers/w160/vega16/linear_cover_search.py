"""Probe global linear coverage by independent-set extensions.

For a saturated independent set I of mass m<1/2 set r=1/2-m. A donor vertex
with I-neighbor mass at most 2z-50z²r is cheap at the tangent z. A disjoint
independent set of cheap vertices of mass at least r supplies a half. Any edges
of this half join I to a donor, so Q≤2r(2z-50z²r)≤1/25 by a square.
Z3 searches only over rational linear forms. A timeout is not an unsat proof.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
from pathlib import Path
from independent_pairs import maximal_sets
from model import ALL, NEIGHBORS,vertices
from lra_probe import decimal, evaluate, sexp

GRID=(F(1,10),F(1,8),F(2,15),F(3,20),F(1,6),F(1,5))


def smt_num(v):
    v=F(v)
    return str(v.numerator) if v.denominator==1 else f'(/ {v.numerator} {v.denominator})'

def massexpr(mask):
    vs=[f'w{j}' for j in vertices(mask)]
    return '0' if not vs else vs[0] if len(vs)==1 else '(+ '+' '.join(vs)+')'

@cache
def cheap_guard(I,j,z):
    a=50*z*z
    return f'(<= {massexpr(I&NEIGHBORS[j])} (+ {smt_num(2*z-a/2)} (* {smt_num(a)} {massexpr(I)})))'

def template_expr(t):
    I,B,k=t
    guards=[f'(>= {massexpr(I|B)} (/ 1 2))']+[cheap_guard(I,j,GRID[k]) for j in vertices(B)]
    return '(and '+' '.join(guards)+')'

def base():
    out=[f'(declare-const w{i} Real)' for i in range(16)]
    def add(a):out.append(f'(assert {a})')
    add(f'(= {massexpr(ALL)} 1)')
    for i in range(16):add(f'(and (>= w{i} 0) (< w{i} (/ 1 5)))')
    for I in maximal_sets():add(f'(< {massexpr(I)} (/ 2 5))')
    add(f'(> {massexpr(255)} (/ 1 2))')
    for i,j in ((8,9),(11,12),(9,14),(12,15)):add(f'(> (+ w{i} w{j}) 0)')
    add('(<= (+ w8 w10 w12 w15) (+ w9 w11 w13 w14))')
    return out

def templates(w):
    total=1
    mass=cache(lambda s:sum(w[i] for i in vertices(s)))
    result=set()
    ims=maximal_sets()
    for I in ims:
        r=F(1,2)-mass(I)
        if r<=0:raise ValueError('I already has a half')
        for k,z in enumerate(GRID):
            limit=2*z-50*z*z*r
            allowed=sum(1<<j for j in vertices(ALL^I) if w[j] and mass(I&NEIGHBORS[j])<=limit)
            donors=set()
            for J in ims:
                b=J&allowed
                if b in donors or mass(b)<r: continue
                donors.add(b)
                v=list(vertices(b))
                for n in range(1,len(v)+1):
                    for ss in combinations(v,n):
                        m=sum(1<<j for j in ss)
                        if mass(m)>=r and all(mass(m^(1<<j))<r for j in ss):
                            result.add((I,m,k))
    return sorted(result)


def run(max_rounds=100, timeout=25000):
    path=Path(__file__).with_name('lra-run.json')
    state=json.loads(path.read_text()) if path.exists() else {'templates':[],'iterations':[]}
    ts=set(map(tuple,state['templates']))
    for roundno in range(max_rounds):
        pre=[f'(set-option :timeout {timeout})','(set-logic QF_LRA)']+base()
        pre += ['(assert (not '+template_expr(t)+'))' for t in sorted(ts)]
        pre += ['(check-sat)','(get-value ('+' '.join('w'+str(i) for i in range(16))+'))']
        raw=evaluate('\n'.join(pre))
        # Z3 may return an error from the get-value command on unknown/unsat.
        if raw.startswith('unsat') or raw.startswith('unknown'):
            state['result']=raw.splitlines()[0];path.write_text(json.dumps(state));print(state['result'],len(ts),flush=True);break
        ast=sexp(raw)
        if ast[0]!='sat':raise ValueError(raw[:400])
        model={k:decimal(v) for k,v in ast[1]}
        w=tuple(model['w'+str(i)] for i in range(16))
        tt=templates(w)
        if not tt:
            state['result']='uncovered';state['exception']=list(map(str,w))
            path.write_text(json.dumps(state));print('UNCOVERED',state['exception'],flush=True);break
        assert not ts.intersection(tt)
        # Include all minimal templates that this separating point witnesses.
        ts.update(tt)
        state['templates']=sorted(ts)
        state['iterations'].append({'new':len(tt),'w':list(map(str,w))})
        path.write_text(json.dumps(state))
        print(len(state['iterations']),len(tt),len(ts),flush=True)

if __name__=='__main__':run()
