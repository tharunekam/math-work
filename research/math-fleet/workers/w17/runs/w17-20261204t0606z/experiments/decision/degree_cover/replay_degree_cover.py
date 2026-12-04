"""Verify a Vega clone-capacity cover, write its exact SMT2 query, and check UNSAT.

Usage: python3 replay_degree_cover.py cover.json query.smt2
Uses Python 3 and the system library libz3.so.4. The finite graph and linear
constraints are checked directly. QF_LRA infeasibility is checked by Z3.
"""
from fractions import Fraction
from pathlib import Path
import ctypes as ct
import json
import sys

N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16)
ALL=65535
def mem(mask):return [v for v in V if mask>>v&1]
def maximal(mask):return all(not (mask&N[v]) if mask>>v&1 else bool(mask&N[v]) for v in V)
def solve(query):
    lib=ct.CDLL('libz3.so.4')
    lib.Z3_mk_config.restype=ct.c_void_p
    lib.Z3_mk_context.argtypes=[ct.c_void_p];lib.Z3_mk_context.restype=ct.c_void_p
    lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p]
    lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
    context=lib.Z3_mk_context(lib.Z3_mk_config())
    return lib.Z3_eval_smtlib2_string(context,query.encode()).decode().strip()
def verify(data):
    assert data['neighborMasks']==N
    mi=[m for m in range(1,65536) if maximal(m)]
    assert mi==data['maximalIndependentMasks'] and len(mi)==30
    grid=data['halfGrid'];degree=Fraction(data['degree'])
    assert grid % 2 == 0 and grid>0
    masks={ALL,255,38144,27136,*N,*mi};clauses=[]
    for row in data['witnesses']:
        s=row['half'];assert len(s)==16 and all(type(t)==int and t>=0 for t in s) and sum(s)==grid//2
        q=sum(s[u]*s[v] for u in V for v in mem(N[u]))
        assert q==row['orderedEnergyNumerator'] and 25*q<=grid*grid
        for groups in row['groupCovers']:
            used=0
            for c,h in groups:
                assert c>0 and c<=ALL and not (used&c) and h==sum(s[v] for v in mem(c)) and h>0
                used|=c;masks.add(c)
            assert sum(h for c,h in groups)==grid//2
            # The quotient supergraph joins two groups whenever the original
            # graph has any edge between them, and has a loop for an internal
            # edge. Its ordered energy at the prescribed group masses must be
            # small. Exact linear mass thresholds then realize any proportional
            # fill in each group, including at equality of available mass.
            q_upper=sum(h*g for c,h in groups for d,g in groups if any(N[v]&d for v in mem(c)))
            assert 25*q_upper<=grid*grid
            clauses.append('(assert (or '+' '.join(f'(< (* {grid} m{c}) {h})' for c,h in groups)+'))')
    lines=['(set-logic QF_LRA)']
    for v in V:lines.extend([f'(declare-const w{v} Real)',f'(assert (>= w{v} 0))'])
    for m in sorted(masks):
        p=['w'+str(v) for v in mem(m)]
        x=p[0] if len(p)==1 else '(+ '+' '.join(p)+')'
        lines.append(f'(define-fun m{m} () Real {x})')
    lines.append(f'(assert (= m{ALL} 1))')
    lines.extend(f'(assert (<= (* {degree.denominator} m{m}) {degree.numerator}))' for m in N)
    lines.extend(f'(assert (<= (* 5 m{m}) 2))' for m in mi)
    lines.extend(['(assert (<= (* 2 m255) 1))','(assert (<= m38144 m27136))'])
    lines+=clauses+['(check-sat)']
    return '\n'.join(lines)+'\n',len(clauses)
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    q,n=verify(data);Path(sys.argv[2]).write_text(q)
    result=solve(q);print('degree',data['degree'],'half vectors',len(data['witnesses']),'group covers',n,'QF_LRA',result,flush=True)
    if result!='unsat':raise SystemExit(1)
