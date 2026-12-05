"""Independent CNF solving for both the small boundary census and the weighted witness."""
from itertools import combinations,product
import ctypes as ct
import json
from pathlib import Path
from anchored_obstruction import EDGES

class Solver:
    """Minimal local libz3 evaluator. No model or unsupported answer counts as a proof."""
    def __init__(self):
        self.lib = ct.CDLL('libz3.so.4')
        def bind(name, result, *arguments):
            f = getattr(self.lib, 'Z3_' + name)
            f.restype, f.argtypes = result, arguments
            return f
        ptr, string = ct.c_void_p, ct.c_char_p
        cfg = bind('mk_config',ptr)()
        self.ctx = bind('mk_context',ptr,ptr)(cfg)
        bind('del_config',None,ptr)(cfg)
        self.evaluate = bind('eval_smtlib2_string',string,ptr,string)
        self.release = bind('del_context',None,ptr)
    def query(self, script):
        return self.evaluate(self.ctx,script.encode()).decode().strip()
    def __del__(self):
        self.release(self.ctx)

def allowed(names, counts):
    clauses=[]
    for bits in product((False,True),repeat=4):
        if sum(bits) not in counts:
            literals = [val(n,not b) for n,b in zip(names,bits)]
            clauses.append('(or '+' '.join(literals)+')')
    return '(and '+' '.join(clauses)+')'


HERE=Path(__file__).resolve().parent
E=EDGES
rows=json.loads((HERE/'small_anchors.json').read_text())
def n(t):
    return 'z'+''.join(map(str,t))
def val(name,b):
    return name if b else '(not '+name+')'
def constraints(k):
    T=list(combinations(range(k),3));Q=list(combinations(range(k),4));s=Solver()
    p='\n'.join('(declare-const '+n(t)+' Bool)' for t in T)+'\n'
    p+='\n'.join('(assert '+allowed([n(t) for t in combinations(q,3)],(0,2,3))+')' for q in Q if q!=(0,1,2,3))+'\n'
    p+='(declare-const clean Bool)\n'
    p+='(assert (ite clean '+allowed([n(t) for t in combinations(range(4),3)],(0,2,3))+' '+allowed([n(t) for t in combinations(range(4),3)],(1,))+'))\n'
    assert s.query(p)==''
    return s
def small():
    result=[]
    for row in rows:
        h=row['heavy'];B=row['heavy_bits'];H=tuple(range(4,h+4));P=list(combinations(H,2));T=list(combinations(H,3));s=constraints(h+4)
        fixed=[val(n(t),(B>>i)&1) for i,t in enumerate(T)]
        valid=[]
        for p in range(1<<len(P)):
            if all(((B>>i)&1)+sum((p>>j)&1 for j,uv in enumerate(P) if set(uv)<=set(t)) in (0,2,3) for i,t in enumerate(T)):
                valid.append(p)
        counts=[0,0,0]
        for r in combinations(valid,4):
            pat=fixed+[val(n((a,*uv)),(r[a]>>j)&1) for a in range(4) for j,uv in enumerate(P)]
            def query(clean):
                out=s.query('(check-sat-assuming ('+val('clean',clean)+' '+' '.join(pat)+'))');assert out in ('sat','unsat');return out=='sat'
            if query(True): counts[0]+=1
            elif query(False): counts[1]+=1
            else: counts[2]+=1
        assert counts[:2]==[row['counts']['clean'],row['counts']['obstructed']]
        result.append(dict(heavy=h,heavy_bits=B,clean=counts[0],one_edge_only=counts[1],neither=counts[2]))
    return result

def unequal():
    s=constraints(9); H=tuple(range(4,9));out=s.query('(assert clean)\n'+'\n'.join('(assert '+val(n(t),t in E)+')' for t in combinations(H,3)));assert out==''
    W=(564,1081,1081,690,237,237,395,120,288); C=122974560
    costs=[(val(n((a,b,c)),(a,b,c) not in E),W[a]*W[b]*W[c]) for a in range(4) for b,c in combinations(H,2)]
    terms='(+ '+' '.join('(ite '+name+' '+str(w)+' 0)' for name,w in costs)+')'
    s.query('(set-option :timeout 120000)\n(push)\n(assert (< '+terms+' '+str(C)+'))')
    below=s.query('(check-sat)');s.query('(pop)\n(assert (= '+terms+' '+str(C)+'))')
    eq=s.query('(check-sat)');assert below=='unsat' and eq=='sat',(below,eq)
    return dict(strictly_cheaper=below,at_threshold=eq)
if __name__=='__main__':
    a=small();print('small-boundary CNF matched',a,flush=True)
    b=unequal();print('weighted CNF',b,flush=True)
    (HERE/'verify_anchor_cnf.json').write_text(json.dumps(dict(small=a,weighted=b),indent=2)+'\n')
