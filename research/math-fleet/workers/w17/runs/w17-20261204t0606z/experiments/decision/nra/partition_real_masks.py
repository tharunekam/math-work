"""Bounded exact QF_NRA separation of canonical Vega H1 mask inequalities.

A SAT result for a finite subset of mask implications is only a relaxation.
The QF_NRA query uses actual products of the same 16 weight variables.
"""
import ctypes as ct
import ctypes.util
import os
import sys
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
ALL=65535
def MEM(mask):return [v for v in range(16) if mask>>v&1]
MAXI=[m for m in range(1,65536) if all(not(m&N[v]) if m>>v&1 else bool(m&N[v]) for v in range(16))]
assert len(MAXI)==30 and all(not N[v]>>v&1 for v in range(16))
assert sum(n.bit_count() for n in N)==82 and all((N[u]>>v&1)==(N[v]>>u&1) for v in range(16) for u in range(16))
# Maximal C5-homomorphic subsets, with public colorings at blob
# 7ab6fa30fafded38107025936ed34b4288a4e81e, needed only by --strong.
HOM=[7039, 7103, 7151, 7159, 7163, 7165, 11647, 11711, 11759, 11767, 11773, 11774, 13951, 14015, 14047, 14063, 14075, 14077, 19451, 23287, 26335, 26363, 27134, 27519, 27583, 27631, 27639, 27645, 27895, 27902, 28375, 28382, 28403, 28410, 28535, 28542, 28647, 28654, 28668, 29407, 31359, 31423, 31471, 31483, 31485, 31551, 31607, 31675, 31719, 31731, 31737, 32415, 32443, 32463, 32477, 32505, 36350, 37879, 38623, 38783, 38847, 38895, 38907, 38909, 39419, 40319, 40383, 40431, 40439, 40445, 40767, 40823, 40891, 40935, 40947, 40953, 42487, 42494, 46303, 46331, 46551, 46558, 46579, 46586, 47007, 47035, 47055, 47069, 47097, 48503, 48510, 48615, 48622, 48636, 50911, 51195, 52478, 52958, 53111, 53118, 53179, 53223, 53230, 53235, 53241, 53242, 53244, 55227, 55289, 56567, 56695, 56807, 56951, 56991, 57019, 57039, 57047, 57053, 57063, 57075, 57081, 57287, 57336, 57854, 58359, 59263, 59327, 59375, 59389, 60279, 60391, 61134, 61148, 61247, 61432, 61663, 61918, 62327, 62367, 62395, 62415, 62423, 62429, 62439, 62451, 62457, 62926, 62940, 63295, 63431, 63739, 63863, 63870, 63931, 63975, 63982, 63987, 63993, 63994, 63996, 64187, 64249, 64455, 64504, 64639, 64703, 64751, 64765, 64831, 65016, 65087, 65223, 65287, 65336, 65472]
class Solver:
    def __init__(self,libpath):
        self.lib=ct.CDLL(libpath or ctypes.util.find_library('z3') or 'libz3.so.4')
        self.lib.Z3_mk_config.restype=ct.c_void_p
        self.lib.Z3_mk_context.argtypes=[ct.c_void_p];self.lib.Z3_mk_context.restype=ct.c_void_p
        self.lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];self.lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
        self.lib.Z3_get_full_version.restype=ct.c_char_p;self.version=self.lib.Z3_get_full_version().decode()
        self.ctx=self.lib.Z3_mk_context(self.lib.Z3_mk_config())
    def run(self,txt):
        out=self.lib.Z3_eval_smtlib2_string(self.ctx,txt.encode()).decode().strip()
        if '(error' in out:raise RuntimeError(out)
        return out
    def model(self):
        txt=self.run('(get-value ('+' '.join(f'w{i}' for i in range(16))+'))')
        entries=re.findall(r'\(w(\d+) (\(/ [^()]+\)|[\d.]+)\)',txt)
        if [int(i) for i,v in entries]!=list(range(16)):raise ValueError(txt)
        return [F(x[3:-1].split()[0])/F(x[3:-1].split()[1]) if x.startswith('(/') else F(x) for i,x in entries]

from fractions import Fraction as F
from pathlib import Path
import argparse,hashlib,json,math,re,time
p=argparse.ArgumentParser();p.add_argument('--timeout',type=int,default=4000)
p.add_argument('--maximum-degree-vertex',type=int,choices=range(16));p.add_argument('--kernel-interior',action='store_true');p.add_argument('--rounds',type=int,default=10);p.add_argument('--strong',action='store_true')
p.add_argument('--solver',choices=['nlsat','default'],default='nlsat')
p.add_argument('--shore-guards',action='store_true',help='add 354 maximal disjoint-independent-shore guards from disjoint_light_shores');p.add_argument('--z3-lib');p.add_argument('--seed-masks',action='append',default=[])
p.add_argument('--total-seconds',type=float,default=120)
p.add_argument('--query',required=True);p.add_argument('--event-log',required=True)
a=p.parse_args()
if a.timeout<1 or a.rounds<1 or a.total_seconds<=0:p.error('timeouts and round count must be positive')
z=Solver(a.z3_lib);query=[];events=[];start=time.monotonic();used=set();seeded=set()
a.nlsat=(a.solver=='nlsat')
def add(t):
    query.append(t);z.run(t)
def plus(xs):
    xs=list(xs)
    return '0' if not xs else xs[0] if len(xs)==1 else '(+ '+' '.join(xs)+')'
def mass(mask):
    return plus(f'w{v}' for v in MEM(mask))
def energy(mask):
    return '(* 2 '+plus(f'(* w{u} w{v})' for u in MEM(mask) for v in MEM(mask&N[u]) if u<v)+')'
def row(I,j,kind):
    J=ALL^(I|(1<<j));R=f'(- (/ 1 2) {mass(I)})'
    q=f'(+ {energy(I)} (* 2 {R} {mass(I&N[j])}))'
    if kind=='paired':
        qc=f'(+ {energy(J)} (* 2 (- w{j} {R}) {mass(J&N[j])}))'
        cost=f'(> (* 25 (+ {q} {qc})) 2)'
    else:cost=f'(> (* 25 {q}) 1)'
    return f'(=> (and (<= {mass(I)} (/ 1 2)) (<= {R} w{j})) {cost})'
def masks(w):
    D=math.lcm(2,*[q.denominator for q in w]);W=[int(v*D) for v in w]
    def direct(I,j):
        m=sum(W[v] for v in MEM(I));t=D//2-m
        s=[W[v] if I>>v&1 else t if v==j else 0 for v in range(16)]
        Q=lambda x:sum(x[u]*x[v] for u in range(16) for v in MEM(N[u]))
        return Q(s),Q(s)+Q([a-b for a,b in zip(W,s)])
    m=[0]*65536;e=[0]*65536
    for i in range(1,65536):
        bit=i&-i;u=bit.bit_length()-1;j=i^bit
        m[i]=W[u]+m[j];e[i]=e[j]+2*W[u]*m[j&N[u]]
    single=None;pair=None;n=0
    for i in range(65536):
        t=D//2-m[i]
        if t<0:continue
        rest=ALL^i
        while rest:
            bit=rest&-rest;rest^=bit;j=bit.bit_length()-1
            if W[j]<t:continue
            n+=1;q=e[i]+2*t*m[i&N[j]];J=ALL^(i|bit)
            q2=q+e[J]+2*(W[j]-t)*m[J&N[j]]
            if single is None or q<single[0]:single=q,i,j
            if pair is None or q2<pair[0]:pair=q2,i,j
    if single is None or pair is None:raise ValueError('no feasible mask on proposed model')
    assert direct(*single[1:])[0]==single[0] and direct(*pair[1:])[1]==pair[0]
    return D,n,single,pair
add(f'(set-logic QF_NRA)(set-option :timeout {a.timeout})(set-option :random-seed 0)')
add(''.join(f'(declare-const w{v} Real)(assert (>= w{v} 0))' for v in range(16)))
add(f'(assert (= {mass(ALL)} 1))(assert (<= {mass(255)} (/ 1 2)))(assert (<= {mass(38144)} {mass(27136)}))')
add(''.join(f'(assert (> (+ w{u} w{v}) 0))' for u,v in [(8,9),(11,12),(9,14),(12,15)]))
add(''.join(f'(assert (< {mass(i)} (/ 2 5)))' for i in MAXI))
add(f'(assert (> (* 25 {energy(ALL)}) 4))')
if a.maximum_degree_vertex is not None:
    v=a.maximum_degree_vertex
    add(''.join(f'(assert (>= {mass(N[v])} {mass(n)}))' for n in N if n!=N[v]))
if a.kernel_interior:
    add(''.join(f'(assert (< w{v} (/ 1 5)))' for v in range(16)))
    add('(assert (or '+' '.join(f'(> (* 40000 {mass(n)}) 13601)' for n in N)+'))')
    for S in range(1,65536):
        if any(N[i]&S for i in MEM(S)):continue
        neighbors=0
        for i in MEM(S):neighbors|=N[i]
        T=ALL^(S|neighbors)
        if not T:continue
        add(f'(assert (< (* {mass(T)} (- {mass(S)} (/ 1 10))) (/ 1 25)))')
        add(f'(assert (or (< (* 50 {mass(S)}) 11) (< (* 2 {mass(S|T)}) 1)))')
if a.strong:
    # These additional exclusions are only valid for a counterexample by
    # earlier independent helper arguments. They do not use a fixed half bank.
    add(''.join(f'(assert (< w{v} (/ 1 5)))' for v in range(16)))
    add('(assert (or '+' '.join(f'(> {mass(i)} (/ 171 500))' for i in N)+'))')
    hom=HOM
    add(''.join(f'(assert (> {mass(ALL^h)} (/ 1 300)))' for h in hom))
    for c in range(65536):
        if c.bit_count()!=5 or any((N[v]&c).bit_count()!=2 for v in MEM(c)):continue
        bad=sum(1<<v for v in range(16) if (N[v]&c).bit_count()<=1);extra=ALL^(c|bad)
        add(f'(assert (> (+ (* 65 {mass(bad)}) (* 30 {mass(extra)})) 2))')
SHORES=[]
if a.shore_guards:
    # P0(I)=Q(w restricted to the complement of I) for independent I.
    inds=[i for i in range(65536) if all(not (N[v]&i) for v in MEM(i))]
    for k,I in enumerate(inds):
        for J in inds[k:]:
            if I&J:continue
            if all((N[v]&I) and (N[v]&J) for v in MEM(ALL^(I|J))):SHORES.append((I,J))
    active=sorted({i for pair in SHORES for i in pair})
    assert len(SHORES)==354 and len(active)==192
    for I in active:add(f'(define-fun p0_{I} () Real {energy(ALL^I)})')
    for I,J in SHORES:add(f'(assert (or (> (* 25 p0_{I}) 2) (> (* 25 p0_{J}) 2)))')
def validate_rational(w):
    assert len(w)==16 and all(x>=0 for x in w) and sum(w)==1
    m=lambda I:sum((w[v] for v in MEM(I)),F(0))
    Q=lambda v:sum((v[x]*v[y] for x in range(16) for y in MEM(N[x])),F(0))
    assert all(w[x]+w[y]>0 for x,y in [(8,9),(11,12),(9,14),(12,15)])
    assert m(255)<=F(1,2) and m(38144)<=m(27136)
    assert 25*Q(w)>4 and all(m(I)<F(2,5) for I in MAXI)
    if a.maximum_degree_vertex is not None:assert m(N[a.maximum_degree_vertex])==max(map(m,N))
    if a.kernel_interior:
        assert max(w)<F(1,5) and max(map(m,N))>F(13601,40000)
        for S in range(1,65536):
            if any(N[i]&S for i in MEM(S)):continue
            neighbors=0
            for i in MEM(S):neighbors|=N[i]
            T=ALL^(S|neighbors)
            assert m(T)*(m(S)-F(1,10))<F(1,25)
            assert m(S)<F(11,50) or m(S|T)<F(1,2)
    if a.strong:
        assert max(w)<F(1,5) and max(map(m,N))>F(171,500)
        assert all(m(ALL^h)>F(1,300) for h in HOM)
        for c in CYCLES:
            bad=sum(1<<v for v in range(16) if (N[v]&c).bit_count()<=1)
            assert 65*m(bad)+30*m(ALL^(c|bad))>2
    if SHORES:
        p0={I:Q([F(0) if I>>v&1 else w[v] for v in range(16)]) for I in {x for pair in SHORES for x in pair}}
        assert all(25*max(p0[I],p0[J])>2 for I,J in SHORES)
    for kind,I,j in used:
        r=F(1,2)-m(I)
        if not 0<=r<=w[j]:continue
        f=[w[v] if I>>v&1 else r if v==j else F(0) for v in range(16)]
        val=Q(f) if kind=='ordinary' else Q(f)+Q([x-y for x,y in zip(w,f)])
        assert 25*val>(1 if kind=='ordinary' else 2)
CYCLES=[c for c in range(65536) if c.bit_count()==5 and all((N[v]&c).bit_count()==2 for v in MEM(c))]
def seed_file(fn):
    data=json.loads(Path(fn).read_text())
    if isinstance(data,dict):data=data['cuts']
    if not isinstance(data,list):raise ValueError('seed file requires a JSON list or a cuts list field')
    for entry in data:
        if not isinstance(entry,list) or len(entry)!=3:raise ValueError('invalid seed row')
        kind,I,j=entry
        if kind not in ('ordinary','paired') or type(I)!=int or type(j)!=int or not 0<=I<=ALL or not 0<=j<16 or I>>j&1:raise ValueError('invalid seed mask/pivot')
        key=kind,I,j
        if key not in used:used.add(key);seeded.add(key);add('(assert '+row(I,j,kind)+')')
for fn in a.seed_masks:seed_file(fn)
def atomic(path,body):
    path=Path(path);tmp=path.with_name(path.name+'.tmp')
    tmp.write_text(body);os.replace(tmp,path)
def snapshot(terminal):
    last_check=f'(check-sat-using (try-for qfnra-nlsat {a.timeout}))' if a.nlsat else '(check-sat)'
    text='\n'.join(query)+'\n'+last_check+'\n';atomic(a.query,text)
    out={'worker_commit':os.environ.get('GITHUB_SHA'),'target_verified':False,'maximum_degree_vertex':a.maximum_degree_vertex,'kernel_interior':a.kernel_interior,'logic':'QF_NRA','z3':z.version,'strong':a.strong,'solver':a.solver,'disjoint_shore_guards':len(SHORES),'timeout_ms':a.timeout,'total_seconds':a.total_seconds,'round_limit':a.rounds,'terminal':terminal,'elapsed':round(time.monotonic()-start,3),'seed_rows':len(seeded),'asserted_mask_implications':len(used),'cuts':[list(k) for k in sorted(used)],'sha256_smt2':hashlib.sha256(text.encode()).hexdigest(),'events':events}
    atomic(a.event_log,json.dumps(out,indent=2)+'\n')
terminal='round_limit';snapshot('initialized')
for k in range(a.rounds):
    remain=int(1000*(a.total_seconds-(time.monotonic()-start)))
    if remain<=0:terminal='total_time_limit';break
    ms=min(a.timeout,remain);z.run(f'(set-option :timeout {ms})')
    t0=time.monotonic();ret=z.run(f'(check-sat-using (try-for qfnra-nlsat {ms}))' if a.nlsat else '(check-sat)')
    ev={'round':k,'solver':ret,'seconds':round(time.monotonic()-t0,3)}
    if ret!='sat':
        if ret=='unknown':ev['reason']=z.run('(get-info :reason-unknown)')
        events.append(ev);terminal=ret;break
    try:
        w=z.model();validate_rational(w);mode='independently checked exact rational'
    except ValueError:
        # Decimal coordinates rank candidate masks only. Each row is tested
        # against the exact current algebraic model before it is asserted.
        z.run('(set-option :pp.decimal true)(set-option :pp.decimal_precision 40)')
        txt=z.run('(get-value ('+' '.join(f'w{i}' for i in range(16))+'))')
        ents=re.findall(r'\(w(\d+) ([0-9.]+)\??\)',txt)
        if len(ents)!=16:
            events.append({**ev,'model':txt});terminal='unparsed_algebraic_model';break
        w=[F(q) for i,q in ents];w=[q/sum(w) for q in w];mode='algebraic numerical proposal; exact row truth queried from solver';ev['decimal_model']=txt
        z.run('(set-option :pp.decimal false)')
    D,n,sing,pair=masks(w);ev.update(model_mode=mode,weights=list(map(str,w)),feasible_masks=n)
    added=[]
    for kind,rr,limit in [('ordinary',sing,1),('paired',pair,2)]:
        en,I,j=rr;ev[kind]={'mask':I,'pivot':j,'energy':str(F(en,D*D))}
        if 25*en>limit*D*D:continue
        term=row(I,j,kind)
        test=z.run(f'(get-value ((not {term})))')
        if not test.endswith('true))'):continue
        if (kind,I,j) in used:raise ValueError('solver returned model violating asserted row')
        used.add((kind,I,j));added.append((kind,I,j,term))
    ev['genuinely_violated']=[[x,y,v] for x,y,v,_ in added];events.append(ev)
    if not added:terminal='no_proposed_violated_row';break
    for kind,I,j,term in added:add('(assert '+term+')')
    snapshot('running')
snapshot(terminal)
print('strong',a.strong,'solver',a.solver,'terminal',terminal,'rounds',len(events),'rows',len(used),'last',events[-1].get('reason','') if events else '',flush=True)
