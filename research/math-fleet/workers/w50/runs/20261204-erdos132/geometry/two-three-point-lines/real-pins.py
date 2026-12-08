"""Classify physically realizable five-pin palettes in the ordered real field."""
import ctypes as C
import hashlib,json,sys
from pathlib import Path
from patterns import patterns,arithmetic_progression
z=C.CDLL('libz3.so.4')
for n,r,a in [('Z3_mk_config',C.c_void_p,[]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_config',None,[C.c_void_p]),('Z3_del_context',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p]),('Z3_get_full_version',C.c_char_p,[])]:
    f=getattr(z,n);f.restype=r;f.argtypes=a

def query(row):
    q=['(set-logic QF_NRA)','(set-option :timeout 15000)','(declare-const t Real)','(declare-const c Real)','(assert (> t (* c c)))']
    for name,data in [('a',row[:3]),('b',row[3:6])]:
        v=arithmetic_progression(data)
        if v is None:q.extend([f'(declare-const {name} Real)',f'(assert (and (not (= {name} 0)) (not (= {name} 1))))'])
        else:q.append(f'(define-fun {name} () Real '+('(/ 1 2)' if v==.5 else str(v))+')')
    p=['1','(* a a)','(* (- a 1) (- a 1))','t','(* t b b)','(* t (- b 1) (- b 1))','(- (+ 1 t) (* 2 c))','(- (+ (* a a) t) (* 2 a c))','(- (+ 1 (* t b b)) (* 2 b c))','(- (+ (* a a) (* t b b)) (* 2 a b c))']
    rev={};names=[]
    for i,k in enumerate(row):
        v=f'p{i}';q.append(f'(define-fun {v} () Real {p[i]})')
        if k in rev:q.append(f'(assert (= {v} {rev[k]}))')
        else:rev[k]=v;names.append(v)
    q.append('(assert (distinct '+' '.join(names)+'))')
    q.append('(check-sat-using qfnra-nlsat)')
    return ('\n'.join(q)+'\n').encode()

def solve(p):
    cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    try:return z.Z3_eval_smtlib2_string(ctx,p).decode().strip()
    finally:z.Z3_del_context(ctx)

def grade(a,b):
    rows=patterns();end=min(b,len(rows));sat=[];unknown=[];h=hashlib.sha256()
    for i in range(a,end):
        p=query(rows[i]);h.update(p);v=solve(p)
        if v=='sat':sat.append(i)
        elif v!='unsat':unknown.append([i,v])
    return {'start':a,'end':end,'inputs_sha256':h.hexdigest(),'z3':z.Z3_get_full_version().decode(),'satisfiable':sat,'unresolved':unknown,'unsatisfiable':end-a-len(sat)-len(unknown)}
if __name__=='__main__':print(json.dumps(grade(*map(int,sys.argv[1:3])),separators=(',',':')))

