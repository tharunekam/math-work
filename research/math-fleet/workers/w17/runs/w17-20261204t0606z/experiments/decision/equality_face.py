"""Exact linear separation tests for the alpha=2/5 equality face.

Run locally with the system libz3 and Python. All model arithmetic below is
rational. We scale weights so that their total is 10.
"""
import argparse
import ctypes as ct
from fractions import Fraction as F
import itertools
import re
import time

N = [2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
ALL = (1 << 16) - 1
MAX_BLOW = [879,891,951,957,1005,1754,1902,1914,1980,2028,2415,2427,2487,2493,2541,2550,3286,3794,3942,3954,4068,4719,4731,4791,4797,4827,4845,6255,6267,6327,6333,6381,7247,7319,7325,7373,7827,7833,7881,8662,9039,9111,9117,9165,9438,10062,10140,10188,12506,12754,13203,13209,13257,14446,14458,14524,14572,14694,14706,14820,15438,15516,15564,20294,20420,24216,24264,26438,26564,29479,29491,29497,31015,31027,31033,31896,31944,36647,36659,36665,40487,40499,40505,42904,42952,45976,46024,47430,47556,48198,48324,52999,55096,56583,56888,59328,60167,61120,62264,62912,63751,64056,64704]
MEM = lambda m: [i for i in range(16) if (m >> i) & 1]
INDS = [m for m in range(65536) if all((N[i] & m) == 0 for i in MEM(m))]
MAXI = [m for m in INDS if all((m >> i & 1) or m & N[i] for i in range(16))]

def rational(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else f'(/ {x.numerator} {x.denominator})'

class Solver:
    def __init__(self):
        self.lib=ct.CDLL('libz3.so.4')
        self.lib.Z3_mk_config.restype=ct.c_void_p
        self.lib.Z3_mk_context.argtypes=[ct.c_void_p]
        self.lib.Z3_mk_context.restype=ct.c_void_p
        self.lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p]
        self.lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
        self.context=self.lib.Z3_mk_context(self.lib.Z3_mk_config())
        self.masks={}
    def run(self,s):
        result=self.lib.Z3_eval_smtlib2_string(self.context,s.encode()).decode().strip()
        if '(error' in result: raise RuntimeError(result)
        return result
    def mass(self,m):
        if not m: return '0'
        if not m & (m-1): return f'w{m.bit_length()-1}'
        if m not in self.masks:
            name=f'm{m}'
            self.masks[m]=name
            values=' '.join(f'w{i}' for i in MEM(m))
            self.run(f'(define-fun {name} () Real (+ {values}))')
        return self.masks[m]
    def model(self):
        text=self.run('(get-value ('+' '.join('w'+str(i) for i in range(16))+'))')
        entries=re.findall(r'\(w(\d+) (\(/ [^()]+\)|[\d.]+)\)',text)
        if len(entries)!=16: raise ValueError(text)
        def parse(s):
            if s.startswith('(/'):
                a,b=s[3:-1].split()
                return F(a)/F(b)
            return F(s)
        return [parse(v) for i,v in entries]

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--base',type=int,default=27136)
    parser.add_argument('--full',action='store_true')
    parser.add_argument('--support-at-least',type=int,default=0)
    parser.add_argument('--min-positive-weight',default='0')
    parser.add_argument('--approx-equality-gap',default='0')
    parser.add_argument('--allow-c5',action='store_true')
    parser.add_argument('--no-side',action='store_true')
    parser.add_argument('--equality-only',action='store_true')
    parser.add_argument('--list-supports',action='store_true')
    parser.add_argument('--known-example',action='store_true')
    parser.add_argument('--focused-equality',action='store_true')
    parser.add_argument('--batch-tangents',action='store_true')
    parser.add_argument('--iterations',type=int,default=60)
    parser.add_argument('--timeout',type=int,default=8000)
    args=parser.parse_args()
    start=time.monotonic()
    z=Solver()
    z.run('(set-logic QF_LRA)(set-option :timeout '+str(args.timeout)+')')
    z.run(''.join(f'(declare-const w{i} Real)(assert ({" > " if args.full else ">="} w{i} 0))' for i in range(16)))
    m=z.mass
    z.run(f'(assert (= {m(ALL)} 10))')
    if args.base:
        z.run(f'(assert (= {m(args.base)} 4))')
    else:
        z.run('(assert (or '+' '.join(f'(= {m(I)} 4)' for I in MAXI)+'))')
    if not args.no_side:
        z.run(f'(assert (<= {m(255)} 5))(assert (<= {m(38144)} {m(27136)}))')
    if args.support_at_least:
        floor=10*F(args.min_positive_weight)
        op='>=' if floor else '>'
        z.run('(assert (>= (+ '+' '.join(f'(ite ({op} w{i} {rational(floor)}) 1 0)' for i in range(16))+f') {args.support_at_least}))')
    if args.known_example:
        fixed=[0,2,0,0,2,0,2,0,2,3,3,2,2,2,0,0]
        z.run(''.join(f'(assert (= w{i} {rational(F(x,2))}))' for i,x in enumerate(fixed)))
    z.run(''.join(f'(assert (<= {m(I)} 4))' for I in MAXI))
    if not args.full and not args.allow_c5:
        z.run(''.join(f'(assert (> {m(ALL ^ blow)} 0))' for blow in MAX_BLOW))
    for I in MAXI:
        if args.focused_equality and I != args.base: continue
        eligible=[]
        clauses=[]
        for J in INDS:
            if not J or I & J: continue
            S=MEM(J)
            prices=sorted({I&N[u] for u in S})
            inside=' '.join(f'(<= {m(p)} 2)' for p in prices)
            available=f'(and (>= {m(J)} 1) {inside})'
            eligible.append(available)
            gap=F(args.approx_equality_gap)
            if gap:
                # b(w)>=1/25-gap forces w_v*(2-price_v)<=200*gap when
                # the weights sum to 10 and the maximum base has mass 4.
                assert gap<=F(1,1000000)
                bins=[F(1,100000),F(1,10000),F(1,1000),F(1,100),
                      F(1,50),F(1,20),F(1,10),F(1,5),F(1,2),F(1),F(2)]
                ties=' '.join(f'(or (< w{v} {rational(g)}) (>= {m(I & N[v])} {rational(2-200*gap/g)}))'
                              for v in S for g in bins if 2*g>200*gap)
            else:
                ties=' '.join(f'(or (= w{v} 0) (= {m(I & N[v])} 2))' for v in S)
            clauses.append(f'(=> {available} (and {ties}))')
        z.run(f'(assert (=> (= {m(I)} 4) (and (or {" ".join(eligible)}) {" ".join(clauses)})))')
    print('setup seconds',round(time.monotonic()-start,2),flush=True)
    for step in range(args.iterations):
        result=z.run('(check-sat)')
        if result!='sat':
            print('result',result,'step',step,flush=True)
            return
        w=z.model()
        if args.list_supports:
            supp=sum(1<<i for i in range(16) if w[i]>0)
            print('support',step,supp,'size',supp.bit_count(),flush=True)
            symmetries=[list(range(16)),[5,4,3,2,1,0,7,6,9,8,13,12,11,10,15,14],[0,1,2,3,4,5,6,7,11,12,13,8,9,10,15,14],[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15]]
            for perm in symmetries:
                sym=sum(1<<perm[i] for i in MEM(supp))
                # If other weights may be positive, block only this exact support.
                lits=[f'(= w{i} 0)' if sym>>i&1 else f'(> w{i} 0)' for i in range(16)]
                z.run('(assert (or '+' '.join(lits)+'))')
            continue
        if args.equality_only:
            print('result sat weights',[str(v) for v in w],flush=True)
            return
        values=[F(0)]*(1<<16)
        for u in range(1,1<<16):
            b=u&-u
            values[u]=values[u^b]+w[b.bit_length()-1]
        target=2-50*F(args.approx_equality_gap)
        best=None
        cuts=[]
        for I in INDS:
            x=values[I]
            if x==0:continue
            for J in INDS:
                if I & J or values[J]==0 or x+values[J]<5:continue
                js=[v for v in MEM(J) if w[v]>0]
                price=max(values[I & N[v]] for v in js)
                q=(5-x)*price
                Jp=sum(1<<v for v in js)
                if best is None or q < best[0]: best=(q,I,Jp,x,price)
                if args.batch_tangents and q < target:
                    tangent=F(round(20*x),20)
                    A=target/(5-tangent)**2
                    B=target/(5-tangent)-A*tangent
                    if price < A*x+B:
                        cuts.append((q,I,Jp,A,B))
        if best[0]>=target:
            print('exact witness',step,'weights',[str(v) for v in w],'common bottleneck',[str(i) for i in best],flush=True)
            return
        if args.batch_tangents and cuts:
            seen=set()
            for q,I,J,A,B in sorted(cuts):
                if (I,J) in seen: continue
                seen.add((I,J))
                ell=f'(+ (* {rational(A)} {m(I)}) {rational(B)})'
                disj=' '.join(f'(>= {m(I & N[v])} {ell})' for v in MEM(J))
                z.run(f'(assert (or (< (+ {m(I)} {m(J)}) 5) {disj}))')
                if len(seen)>=64:break
            print('batch',step+1,'cuts',len(seen),'score',str(best[0]),'elapsed',round(time.monotonic()-start,1),flush=True)
            continue
        _,I,J,x,price=best
        # Tangent to 2/(5-massI) at x; below the threshold everywhere.
        A=target/(5-x)**2
        B=target/(5-x)-A*x
        ell=f'(+ (* {rational(A)} {m(I)}) {rational(B)})'
        disj=' '.join(f'(>= {m(I & N[v])} {ell})' for v in MEM(J))
        z.run(f'(assert (or (< (+ {m(I)} {m(J)}) 5) {disj}))')
        if step%10==0: print('cuts',step+1,'score',str(best[0]),'seconds',round(time.monotonic()-start,1),flush=True)
    print('iteration budget reached',flush=True)

if __name__=='__main__': main()

