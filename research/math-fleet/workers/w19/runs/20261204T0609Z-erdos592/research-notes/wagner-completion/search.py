"""Triangle-free, induced-C6-free completions of five pentagons over an edge.
The third vertices form an induced 5-cycle. No injectivity is assumed of the
physical realization; the finite labels here are abstract distinct positions.
"""
import ctypes as ct
from itertools import combinations
import json
from pathlib import Path
import re

vertices=range(17)
a,b=0,1
c=lambda i:2+i%5
x=lambda i:7+i%5
z=lambda i:12+i%5
pairs=list(combinations(vertices,2))
key=lambda u,v:tuple(sorted((u,v)))
name=lambda p:f'e{p[0]}_{p[1]}'

class Solver:
    def __init__(self):
        z3=ct.CDLL('libz3.so.4')
        z3.Z3_mk_config.restype=ct.c_void_p
        z3.Z3_mk_context.argtypes=[ct.c_void_p]
        z3.Z3_mk_context.restype=ct.c_void_p
        z3.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p]
        z3.Z3_eval_smtlib2_string.restype=ct.c_char_p
        self.z3=z3
        self.ctx=z3.Z3_mk_context(z3.Z3_mk_config())
    def run(self,s):
        t=self.z3.Z3_eval_smtlib2_string(self.ctx,s.encode()).decode()
        if 'error' in t: raise ValueError(t)
        return t
def pentagon(v):
    return {key(v[i],v[(i+1)%5]) for i in range(5)}
def fixed():
    imposed={}
    for v in [[a,b,z(i),c(i),x(i)] for i in range(5)]+[[c(i) for i in range(5)]]:
        es=pentagon(v)
        for i,j in combinations(v,2):
            p=key(i,j)
            assert p not in imposed or imposed[p]==(p in es)
            imposed[p]=p in es
    return imposed
def lit(p,positive):
    return name(p) if positive else f'(not {name(p)})'
def clause(terms):
    return '(assert (or '+' '.join(terms)+'))'
def cycles(E):
    for vs in combinations(vertices,6):
        if all(sum(key(i,j) in E for j in vs)==2 for i in vs): # no triangles, so connected
            yield vs
def go():
    s=Solver()
    s.run('\n'.join(f'(declare-const {name(p)} Bool)' for p in pairs))
    imposed=fixed()
    s.run('\n'.join(f'(assert {lit(p,v)})' for p,v in imposed.items()))
    s.run('\n'.join(clause(lit(p,False) for p in combinations(tri,2)) for tri in combinations(vertices,3)))
    passes=0;forbidden=[]
    while True:
        r=s.run('(check-sat)').strip()
        if r=='unsat':
            print('unsat',passes,len(forbidden),flush=True);break
        assert r=='sat',r
        vals=s.run('(get-value ('+' '.join(map(name,pairs))+'))')
        E={(int(i),int(j)) for i,j,truth in re.findall(r'\(e(\d+)_(\d+) (true|false)\)',vals) if truth=='true'}
        assert all((p in E)==v for p,v in imposed.items())
        assert all(sum(p in E for p in combinations(t,2))<3 for t in combinations(vertices,3))
        cs=list(cycles(E))
        if not cs:
            print('sat',passes,len(forbidden),sorted(E),flush=True);break
        new=[]
        for vs in cs:
            bits=[(p,p in E) for p in combinations(vs,2)]
            new.append(clause(lit(p,not value) for p,value in bits))
            forbidden.append([list(vs),[list(p) for p,value in bits if value]])
        s.run('\n'.join(new));passes+=1
        if passes%10==0: print('iterations',passes,len(forbidden),flush=True)
    out={'status':r,'iterations':passes,'cycle_exclusions':forbidden}
    if r=='sat':out['edges']=sorted(E)
    Path('/tmp/w19-pentagon17-sat.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':go()
