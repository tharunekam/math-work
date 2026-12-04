#!/usr/bin/env python3
"""Bounded exact capacity-cover search for one possible maximum-degree vertex of RemainingMixed.
Every generated capacity profile is verified before adding. Only final UNSAT
covers the whole branch, and that is an external LRA result, never Lean H1 acceptance.
"""
import argparse, ctypes, gzip, itertools, json, math, os, subprocess, sys, time
from fractions import Fraction as F
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from equality_face import N,MAXI,MEM,Solver,rational
ALL=65535;V=range(16);D=1000
ap=argparse.ArgumentParser()
ap.add_argument('--lead',type=int,required=True,choices=range(16))
ap.add_argument('--seconds',type=int,default=220)
ap.add_argument('--limit',type=int,default=2400)
ap.add_argument('--timeout',type=int,default=6500)
ap.add_argument('--out',required=True)
args=ap.parse_args();out=Path(args.out);out.mkdir(exist_ok=True,parents=True)
z=Solver();z.run('(set-logic QF_LRA)')
definitions=[];defined=set();assertions=[];profiles=[];seen=set()
def m(k):
    if not k:return '0'
    if k not in defined:
        ps=['w%d'%i for i in MEM(k)];expr=ps[0] if len(ps)==1 else '(+ '+' '.join(ps)+')'
        line=f'(define-fun m{k} () Real {expr})';defined.add(k);definitions.append(line);z.run(line)
    return 'm'+str(k)
def add(expr):
    line='(assert '+expr+')';assertions.append(line);z.run(line)
decls=[f'(declare-const w{i} Real)' for i in V]
z.run(''.join(decls))
for i in V:add(f'(and (>= w{i} 0) (<= (* 5 w{i}) 1))')
add(f'(= {m(ALL)} 1)');add(f'(<= (* 2 {m(255)}) 1)');add(f'(<= {m(38144)} {m(27136)})')
for I in MAXI:add(f'(<= (* 5 {m(I)}) 2)')
for i in V:add(f'(<= {m(N[i])} {m(N[args.lead])})')
add(f'(>= (* 40000 {m(N[args.lead])}) 13601)')
for c in itertools.combinations(V,5):
    S=sum(1<<i for i in c)
    if any((N[i]&S).bit_count()!=2 for i in c):continue
    bad=sum(1<<i for i in V if (N[i]&S).bit_count()<=1);tw=ALL^(S|bad)
    add(f'(>= (* 5 (+ (* 13 {m(bad)}) (* 6 {m(tw)}))) 2)')
    add('(or '+f'(>= (* 20 {m(ALL^S)}) 1) '+' '.join(f'(<= (* 50 w{i}) 9)' for i in c)+')')
base_rows=len(assertions)
def insert(gs):
    gs=tuple(sorted((int(s),int(h)) for s,h in gs))
    if gs in seen:return
    u=0
    for s,h in gs:
        if s<=0 or s>ALL or u&s or h<=0:raise ValueError('invalid capacity group')
        u|=s
    if sum(h for s,h in gs)!=D//2:raise ValueError('wrong demanded mass')
    Q=sum(h*k for s,h in gs for t,k in gs if any(N[i]&t for i in MEM(s)))
    if 25*Q>D*D:raise ValueError('unsafe quotient energy')
    add('(or '+' '.join(f'(< (* {D} {m(s)}) {h})' for s,h in gs)+')')
    profiles.append(gs);seen.add(gs)
# These fixed pentagon allocations work independently of the equality classification.
for S,colors in json.loads((HERE/'c5_seed_colorings.json').read_text()):
    vs=MEM(S)
    assert len(colors)==len(vs) and all(a in range(5) for a in colors)
    assert all((colors[i]-colors[j])%5 in (1,4) for i in range(len(vs)) for j in range(i) if N[vs[i]]>>vs[j]&1)
    cs=[sum(1<<v for v,a in zip(vs,colors) if a==k) for k in range(5)]
    for k in range(5):
        for j in [(k+3)%5,(k+4)%5]:
            if cs[k] and cs[(k+2)%5] and cs[j]:insert([(cs[k],200),(cs[(k+2)%5],200),(cs[j],100)])
# import previously generated profiles as globally valid witnesses, irrespective of their discovery domain
for row in json.loads((HERE/'cover_341.json').read_text())['witnesses']:
    for gs in row['groupCovers']:insert(gs)
seed=len(profiles)
oracle=subprocess.Popen([str(HERE/'half_oracle')],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def find(w,buf):
    caps=[max(0,(D*v).__floor__()-buf) for v in w]
    print(D,*caps,file=oracle.stdin,flush=True);line=oracle.stdout.readline().strip()
    if line=='none':return None
    row=list(map(int,line.split()));q,s=row[0],row[1:]
    if len(s)!=16 or sum(s)!=D//2 or any(x<0 or x>c for x,c in zip(s,caps)):raise ValueError('wrong integer half')
    if q!=sum(s[i]*s[j] for i in V for j in MEM(N[i])):raise ValueError('wrong energy')
    return s if 25*q<=D*D else None
def groups(s):
 U=sum(1<<i for i,v in enumerate(s) if v)
 parts={}
 for i in MEM(U):parts.setdefault(N[i]&U,0);parts[N[i]&U]|=1<<i
 seeds=list(parts.values());h=[sum(s[v] for v in MEM(k)) for k in seeds]
 forbidden=[sum((1<<j) for j,kk in enumerate(seeds) if not(kk & N[MEM(k)[0]])) for k in seeds]
 unused=MEM(ALL^U);out=set()
 for order in [unused,list(reversed(unused))]:
  for rev in [False,True]:
   cs=seeds.copy()
   for u in order:
    candidates=[k for k in range(len(cs)) if all(not(N[u]&cs[j]) for j in MEM(forbidden[k]))]
    if candidates:
     a=(min if rev else max)(candidates,key=lambda k:h[k]/cs[k].bit_count())
     cs[a]|=1<<u
   # Direct check: every allowed edge in extended groups was also in quotient.
   for k in range(len(cs)):
    assert all(not any(N[u]&cs[j] for u in MEM(cs[k])) for j in MEM(forbidden[k]))
   out.add(tuple(zip(cs,h)))
 return out

start=time.monotonic();reason='budget';last=None;nsteps=0;ans='unresolved'
def write_report():
    obj={'worker_commit':os.environ.get('GITHUB_SHA'),'lead':args.lead,'grid':D,'base_constraints':base_rows,'seed_profiles':seed,'total_profiles':len(profiles),'learned_steps':nsteps,'status':ans,'reason':reason,'last_partial_model':last,'seconds':round(time.monotonic()-start,2),'target_verified':False}
    (out/'result.json').write_text(json.dumps(obj,indent=2)+'\n')
    with gzip.open(out/'profiles.json.gz','wt') as f:json.dump(profiles,f,separators=(',',':'))
    with gzip.open(out/'cover.smt2.gz','wt') as f:f.write('\n'.join(['(set-logic QF_LRA)',*decls,*definitions,*assertions,'(check-sat)'])+'\n')
    print('W17_CAPACITY_SEARCH='+json.dumps(obj,separators=(',',':')),flush=True)
try:
    for k in range(args.limit):
        if time.monotonic()-start>=args.seconds:break
        result=z.run(f'(set-option :timeout {args.timeout})(check-sat)')
        if result=='unsat':ans='externally_covered';reason='QF_LRA unsat with all finite profiles checked';last=None;break
        if result!='sat':reason='solver '+result;break
        w=z.model();last=[str(v) for v in w];s=None
        for buf in [32,16,8,4,2,1,0]:
            s=find(w,buf)
            if s is not None:break
        if s is None:reason='no integer witness on this grid at last model; not a counterexample';break
        before=len(profiles)
        for gs in groups(s):insert(gs)
        if before==len(profiles):raise ValueError('no new valid exclusion for solver model')
        nsteps+=1
        if nsteps%150==0:write_report()
finally:
    oracle.terminate();write_report()
