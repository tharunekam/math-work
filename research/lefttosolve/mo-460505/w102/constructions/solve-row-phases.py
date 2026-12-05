"""Exact phase search for one simple 2-(9,3,3) design using symmetric-square conflicts.

The square oracle returns short sets of oriented row blocks forcing a 27-point
plane plus an outside point. Every blocking clause is expanded under row-phase
shifts and global reversal. Solver UNSAT excludes that quotient class.
"""
import argparse,ctypes as C, hashlib, json, re, time
from itertools import combinations,product
from pathlib import Path
root=Path(__file__).parent
class Solver:
    def __init__(self):
        self.lib=C.CDLL('/lib/x86_64-linux-gnu/libz3.so.4');z=self.lib
        z.Z3_mk_config.restype=C.c_void_p;z.Z3_mk_context.argtypes=[C.c_void_p];z.Z3_mk_context.restype=C.c_void_p
        z.Z3_eval_smtlib2_string.argtypes=[C.c_void_p,C.c_char_p];z.Z3_eval_smtlib2_string.restype=C.c_char_p
        self.ctx=z.Z3_mk_context(z.Z3_mk_config())
    def query(self,s):return self.lib.Z3_eval_smtlib2_string(self.ctx,s.encode()).decode()

def solve(ix,max_models,verbose=False):
    cat=(root/'nine-designs.txt').read_text().splitlines();T=list(combinations(range(9),3));blocks=[T[int(k)]for k in cat[ix].split()]
    names=lambda x:f'x{x}';allowed=[set(range(9))for _ in blocks]
    def delta(t,o,i,j):
        vals=(0,o//3,o%3);return (vals[t.index(j)]-vals[t.index(i)])%3
    pairs={e:[]for e in combinations(range(9),2)}
    for i,b in enumerate(blocks):
        for e in combinations(b,2):pairs[e].append(i)
    for i in range(1,9):
        b=pairs[0,i][0];allowed[b]={o for o in allowed[b] if not delta(blocks[b],o,0,i)}
    b=pairs[0,1][1];allowed[b]={o for o in allowed[b]if delta(blocks[b],o,0,1)==1}
    s=Solver();init=[]
    for i,opts in enumerate(allowed):
        init.extend(f'(declare-const x{9*i+o} Bool)' for o in sorted(opts));names0=' '.join(names(9*i+o)for o in sorted(opts));init.append(f'(assert (or {names0}))(assert ((_ at-most 1) {names0}))')
    for e,bs in pairs.items():
        for v in range(3):
            os=[9*i+o for i in bs for o in allowed[i] if delta(blocks[i],o,*e)==v];vv=' '.join(map(names,os));
            if len(os)>1:init.append(f'(assert ((_ at-most 1) {vv}))')
    assert not s.query(''.join(init)).strip();query='(get-value ('+' '.join(names(9*i+o)for i,opts in enumerate(allowed)for o in sorted(opts))+'))';
    lib=C.CDLL('/tmp/square-conflicts.so');B=(C.c_int*108)(*(v for t in blocks for v in t));M=(C.c_uint64*512)();
    known=set(); clauses=set(); trace=hashlib.sha256();t0=time.monotonic();result='limit';stats={}
    for n in range(max_models):
        answer=s.query('(check-sat)').strip()
        if answer=='unsat':result='unsat';break
        assert answer=='sat',answer
        ids=sorted(map(int,re.findall(r'\(x(\d+) true\)',s.query(query))));assert len(ids)==36
        options=[x%9 for x in ids];cnt=lib.square_conflicts(B,(C.c_int*36)(*options),M,512)
        assert cnt>=0
        if not cnt:result='survivor';stats['surviving_orientations']=options;break
        output=[]
        for m in M[:cnt]:
            bs=[i for i in range(36)if m>>i&1];vs=sorted(set().union(*(set(blocks[i])for i in bs)))
            if len(vs)>7:continue
            # All row offsets in the support, modulo a single global constant.
            normalized=None;orbit=set()
            relative=[(blocks[i][0],blocks[i][1],blocks[i][2],*divmod(options[i],3)) for i in bs]
            for t in product(range(3),repeat=len(vs)-1):
                offsets=dict(zip(vs,(0,)+t))
                d=tuple(3*((p+offsets[b]-offsets[a])%3)+(q+offsets[c]-offsets[a])%3 for a,b,c,p,q in relative)
                for pat in [d,tuple(3*(-(o//3)%3)+(-o%3)for o in d)]:
                    if all(o in allowed[i] for i,o in zip(bs,pat)):orbit.add(tuple(9*i+o for i,o in zip(bs,pat)))
            representative=min(orbit);key=tuple(bs),representative
            if key in known:continue
            known.add(key);trace.update(repr((ids,m)).encode())
            for cl in orbit:
                if cl in clauses:continue
                clauses.add(cl);output.append('(assert (not (and '+' '.join(map(names,cl))+')))')
        if not output:
            # Always block an actually witnessed bad pattern, including larger supports.
            bs=[i for i in range(36)if M[0]>>i&1];ids0=tuple(ids[i]for i in bs);assert ids0 not in clauses
            clauses.add(ids0);output.append('(assert (not (and '+' '.join(map(names,ids0))+')))')
        assert not s.query(''.join(output)).strip()
        if verbose and n%10==0:print('refinement',ix,n,len(known),len(clauses),time.monotonic()-t0,flush=True)
    stats.update(design=ix,outcome=result,models=n if result=='unsat' else n+1,clause_orbits=len(known),clauses=len(clauses),witness_digest=trace.hexdigest(),seconds=round(time.monotonic()-t0,3));return stats
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=1);p.add_argument('--models',type=int,default=2000);p.add_argument('--verbose',action='store_true');a=p.parse_args()
    for i in range(a.start,a.start+a.count):print(json.dumps(solve(i,a.models,a.verbose)),flush=True)
