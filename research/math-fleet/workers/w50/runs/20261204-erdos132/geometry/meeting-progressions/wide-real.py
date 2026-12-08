"""Replay the open three-parameter affine cells over the real closed field of reals."""
import ctypes as C
import hashlib, json, sys
from pathlib import Path

def affine(q):
    terms = [str(int(q[0]))]
    terms += [f'(* {int(v)} z{i})' for i,v in enumerate(q[1:]) if int(v)]
    return '(+ ' + ' '.join(terms) + ')' if len(terms)>1 else terms[0]

def script(c):
    D=int(c['D'])
    text=['(set-logic QF_NRA)','(set-option :timeout 90000)']
    add=text.append
    for j in range(c['dim']):
        add(f'(declare-const z{j} Real)')
    def define(n,p,sort='Real'):
        add(f'(define-fun {n} () {sort} {p})')
    def assume(p):
        add(f'(assert {p})')
    define('t',affine(c['t']));define('b',affine(c['c']))
    define('h',f'(- (* {D} t) (* b b))')
    assume('(> t 0)');assume('(> h 0)')
    assume('(>= b 0)' if c['m'] else f'(<= t {D})')
    for i,p in enumerate(c['L']):
        define(f'l{i}',affine(p));assume(f'(> l{i} 0)')
    assume('(distinct '+' '.join(f'l{i}' for i in range(8))+')')
    for q in c['guards']:assume(f'(not (= {affine(q)} 0))')
    def metric(x,y):return f'(+ (* {D} t {x} {x}) (* {D*D} {y} {y}) (* {-2*D} b {x} {y}))'
    card=0
    def cardinal(bits,k):
        nonlocal card
        if k<=0:return 'true'
        if k>len(bits):return 'false'
        card+=1;prev=['true']+['false']*k
        for i,bit in enumerate(bits):
            new=['true']
            for j in range(1,k+1):
                v=f'c{card}_{i}_{j}'
                define(v,f'(or {prev[j]} (and {bit} {prev[j-1]}))','Bool')
                new.append(v)
            prev=new
        return prev[k]
    picks=[];radii=[[] for _ in range(8)]
    for j,(r,i,k) in enumerate(c['w']):
        x=f'x{j}';y=f'y{j}';s=f's{j}';picks.append(s);radii[r].append(s);add(f'(declare-const {s} Bool)')
        define(x,f'(- (+ l{r} {D}) l{i})');define(y,f'(- (+ l{r} t) l{k})')
        if not c['m']:
            assume(f'(=> (and {s} (= t {D})) (not (= (* 2 (+ {D} b) (+ l{r} {2*D})) (* {3*D} (+ {x} {y})))))')
        assume(f'(=> {s} (and (not (= (* {D} {y}) (* b {x}))) (not (= (* t {x}) (* b {y}))) (= {metric(x,y)} (* {4*D} l{r} h))))')
    assume(cardinal(picks,12))
    for r,ss in enumerate(radii):assume('(not '+cardinal(ss,c['cap'][r]+1)+')')
    for i in range(len(picks)):
        for j in range(i):
            for mx,my in (('0','0') if c['m'] else (str(4*D),'(* 4 b)'),('(* 4 b)','(* 4 t)')):
                assume(f'(=> (and s{i} s{j}) (not (and (= (+ x{i} x{j}) {mx}) (= (+ y{i} y{j}) {my}))))')
            v=f'm{i}_{j}';define(v,metric(f'(- x{i} x{j})',f'(- y{i} y{j})'))
            tests=' '.join(f'(= {v} (* {4*D} l{k} h))' for k in range(8))
            assume(f'(=> (and s{i} s{j}) (or {tests}))')
    add('(check-sat-using qfnra-nlsat)')
    return '\n'.join(text)+'\n'

z=C.CDLL('libz3.so.4')
for name,res,args in [('Z3_mk_config',C.c_void_p,[]),('Z3_del_config',None,[C.c_void_p]),('Z3_mk_context',C.c_void_p,[C.c_void_p]),('Z3_del_context',None,[C.c_void_p]),('Z3_eval_smtlib2_string',C.c_char_p,[C.c_void_p,C.c_char_p]),('Z3_get_full_version',C.c_char_p,[])]:
    f=getattr(z,name);f.restype=res;f.argtypes=args
def run(c):
    p=script(c).encode();cfg=z.Z3_mk_config();ctx=z.Z3_mk_context(cfg);z.Z3_del_config(cfg)
    try:out=z.Z3_eval_smtlib2_string(ctx,p).decode().strip()
    finally:z.Z3_del_context(ctx)
    return {'shape':[c['m'],c['i']],'words':len(c['w']),'dim':c['dim'],'input_sha256':hashlib.sha256(p).hexdigest(),'decision':out}
if __name__=='__main__':
    rows=json.loads(Path('wide-input.json').read_text())
    a,b=map(int,sys.argv[1:3]);out=[]
    for j in range(a,min(b,len(rows))):
        q=run(rows[j]);out.append(q);print(j,q['decision'],flush=True,file=sys.stderr)
    print(json.dumps({'start':a,'end':min(b,len(rows)),'z3':z.Z3_get_full_version().decode(),'results':out},separators=(',',':')))

