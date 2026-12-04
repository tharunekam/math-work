#!/usr/bin/env python3
"""Merge independent profile banks, audit their universal witnesses, and probe the actual remaining linear domain."""
import argparse,ctypes as ct,gzip,hashlib,io,itertools,json,math,re,sys,zipfile
from fractions import Fraction as F
from pathlib import Path
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
ALL=65535; V=range(16); G=1000
def vs(m):return [v for v in V if m>>v&1]
def sha(b):return hashlib.sha256(b).hexdigest()
def nbr(k):
 n=0
 for i in vs(k):n|=N[i]
 return n
def plus(x):return x[0] if len(x)==1 else '(+ '+' '.join(x)+')'
def qval(x):return str(x.numerator) if x.denominator==1 else f'(/ {x.numerator} {x.denominator})'
def check(data,out):
 profs=set();meta=[];used={}
 def nb(s):
  if s not in used:used[s]=nbr(s)
  return used[s]
 for file in sorted(data.glob('*.zip'),key=lambda p:int(p.stem)):
  with zipfile.ZipFile(file) as z:
   row=json.loads(z.read('result.json'));P=json.loads(gzip.decompress(z.read('profiles.json.gz')))
   assert row['worker_commit']=='6cea51b764f150c9ff444f54595da6235d4bc7e8' and row['target_verified'] is False and row['total_profiles']==len(P) and row['lead']==int(file.stem)
   row['zip_sha256']=sha(file.read_bytes());meta.append(row)
   for groups in P:profs.add(tuple(sorted((int(s),int(h)) for s,h in groups)))
 assert {r['lead'] for r in meta}==set(V)
 mx=0
 for p in profs:
  u=h=0
  for k,t in p:
   assert k>0 and k<=ALL and t>0 and not k&u
   u|=k;h+=t
  assert h==G//2
  en=sum(h*t for k,h in p for l,t in p if nb(k)&l);mx=max(mx,en)
  assert 25*en<=G*G
 P=sorted(profs)
 blob=gzip.compress(json.dumps(P,separators=(',',':')).encode(),compresslevel=7,mtime=0)
 (out/'union_profiles.json.gz').write_bytes(blob)
 report={'run_id':47310093631,'source_commit':meta[0]['worker_commit'],'partitions':meta,'steps':sum(x['learned_steps'] for x in meta),'individual_profile_counts':sum(x['total_profiles'] for x in meta),'distinct_profiles':len(P),'maximum_quotient_ordered_numerator':mx,'energy_denominator':G*G,'archive_gzip_sha256':sha(blob),'target_verified':False}
 return P,report
def global_query(P,ms):
 decl=[f'(declare-const w{i} Real)' for i in V];defs=[];uses={};asrt=[]
 def m(k):
  if not k:return '0'
  if k not in uses:
   uses[k]='m'+str(k);defs.append(f'(define-fun m{k} () Real '+plus([f'w{i}' for i in vs(k)])+')')
  return uses[k]
 def A(x):asrt.append('(assert '+x+')')
 for i in V:A(f'(and (>= w{i} 0) (< (* 5 w{i}) 1))')
 A(f'(= {m(ALL)} 1)');A(f'(<= (* 2 {m(255)}) 1)');A(f'(<= {m(38144)} {m(27136)})')
 for i,j in [(8,9),(11,12),(9,14),(12,15)]:A(f'(> (+ w{i} w{j}) 0)')
 inds=[k for k in range(1,65536) if not (k&nbr(k))]
 for s in inds:
  if all(s>>i&1 or s&N[i] for i in V):A(f'(< (* 5 {m(s)}) 2)')
 A('(or '+' '.join(f'(> (* 40000 {m(n)}) 13601)' for n in N)+')')
 for c in itertools.combinations(V,5):
  s=sum(1<<i for i in c)
  if any((N[i]&s).bit_count()!=2 for i in c):continue
  bad=sum(1<<i for i in V if (N[i]&s).bit_count()<=1);tw=ALL^(s|bad)
  A(f'(> (* 5 (+ (* 13 {m(bad)}) (* 6 {m(tw)}))) 2)')
  A('(or '+f'(> (* 20 {m(ALL^s)}) 1) '+' '.join(f'(< (* 50 w{i}) 9)' for i in c)+')')
 # A finite subset of the proved independent-base restrictions; all are necessary for no sparse mask.
 for s in inds:
  T=ALL^(s|nbr(s))
  if not T:continue
  for a in [F(1,5),F(1,4),F(3,10),F(7,20),F(3,8)]:
   t=1/(25*(a-F(1,10)))
   A(f'(or (< {m(s)} {qval(a)}) (< {m(T)} {qval(t)}))')
 for pp in P:A('(or '+' '.join(f'(< (* 1000 {m(k)}) {h})' for k,h in pp)+')')
 return '\n'.join(['(set-logic QF_LRA)',f'(set-option :timeout {ms})',*decl,*defs,*asrt,'(check-sat)'])+'\n'
def solver(q):
 lib=ct.CDLL('libz3.so.4');lib.Z3_mk_config.restype=ct.c_void_p;lib.Z3_mk_context.argtypes=[ct.c_void_p];lib.Z3_mk_context.restype=ct.c_void_p;lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
 c=lib.Z3_mk_context(lib.Z3_mk_config())
 run=lambda s:lib.Z3_eval_smtlib2_string(c,s.encode()).decode().strip()
 ret=run(q);out={'status':ret}
 if ret=='sat':out['rational_model']=run('(get-value ('+' '.join('w'+str(i) for i in V)+'))')
 elif ret=='unknown':out['reason']=run('(get-info :reason-unknown)')
 elif ret!='unsat':raise ValueError('solver error')
 return out

"""Finite motif catalog for a four-aggregate ordinary-half sufficient region.
A,B are independent; C,D are isolated in I=A+B+C+D; pivot-neighbors inside I are C.
Thus Q(choose) <= 2 m(A)m(B)+2 m(C)(1/2-m(I)).
No solver result or global coverage is asserted by enumeration alone.
"""
import json,itertools
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];ALL=65535
bits=lambda s:[i for i in range(16) if s>>i&1]
def enumerate_motifs():
 out=[]
 for I in range(65536):
  iso=sum(1<<i for i in bits(I) if not N[i]&I)
  if iso.bit_count()<2:continue
  H=I^iso
  if not H:continue
  left=H;comps=[];ok=True
  while left and ok:
   root=(left&-left).bit_length()-1
   stack=[root];colors={root:0};parts=[0,0]
   while stack and ok:
    i=stack.pop();parts[colors[i]]|=1<<i;left&=~(1<<i)
    for j in bits(N[i]&H):
     if j in colors:
      if colors[j]==colors[i]:ok=False;break
     else:colors[j]=1-colors[i];stack.append(j)
   comps.append(parts)
  if not ok:continue
  pairs=[]
  for choices in itertools.product([0,1],repeat=len(comps)):
   A=sum(p[k] for p,k in zip(comps,choices));B=H^A
   pairs.append((A,B))
  for j in bits(ALL^I):
   if N[j]&H:continue
   C=N[j]&iso;D=iso^C
   if not C or not D:continue
   for A,B in pairs:out.append([I,j,A,B,C,D])
 return out


import base64,multiprocessing as mp,os,termios,time
PROFILES=[["1/10","1/10","1/10","1/10"],["2/25","2/25","3/25","8/75"],["3/50","3/50","7/50","43/350"],["2/25","2/25","2/25","9/50"],["1/20","1/20","1/10","1/5"]]
SUPPORTS=[879,891,951,957,1005,1754,1902,1914,1980,2028,2415,2427,2487,2493,2541,2550,3286,3794,3942,3954,4068,4719,4731,4791,4797,4827,4845,6255,6267,6327,6333,6381,7247,7319,7325,7373,7827,7833,7881,8662,9039,9111,9117,9165,9438,10062,10140,10188,12506,12754,13203,13209,13257,14446,14458,14524,14572,14694,14706,14820,15438,15516,15564,20294,20420,24216,24264,26438,26564,29479,29491,29497,31015,31027,31033,31896,31944,36647,36659,36665,40487,40499,40505,42904,42952,45976,46024,47430,47556,48198,48324,52999,55096,56583,56888,59328,60167,61120,62264,62912,63751,64056,64704]
def parsed_model(s):
 toks=re.findall(r'\(|\)|[^\s()]+',s);at=0
 def parse():
  nonlocal at
  t=toks[at];at+=1
  if t!='(':return t
  out=[]
  while toks[at]!=')':out.append(parse())
  at+=1;return out
 def val(x):
  if isinstance(x,str):return F(x)
  if x[0]=='/':return val(x[1])/val(x[2])
  if x[0]=='-':return -val(x[1])
  raise ValueError(x)
 arr=parse();assert [x[0] for x in arr]==['w'+str(i) for i in V]
 return [val(x[1]) for x in arr]
def exact_audit(w,P,motifs,profiles,alpha):
 D=math.lcm(*[x.denominator for x in w]);a=[int(x*D) for x in w]
 mass=[0]*65536;en=[0]*65536
 for s in range(1,65536):
  b=s&-s;i=b.bit_length()-1;t=s^b;mass[s]=mass[t]+a[i];en[s]=en[t]+2*a[i]*sum(a[j] for j in vs(t&N[i]))
 assert min(a)>=0 and sum(a)==D and all(5*x<D for x in a)
 assert 2*mass[255]<=D and mass[38144]<=mass[27136]
 assert all(a[i]+a[j]>0 for i,j in [(8,9),(11,12),(9,14),(12,15)])
 inds=[k for k in range(1,65536) if not(k&nbr(k))]
 assert all(5*mass[k]<2*D for k in inds)
 assert max(mass[n] for n in N)*40000>13601*D
 if alpha is not None:assert max(mass[k] for k in inds)<=alpha*D
 cyc=0
 for c in itertools.combinations(V,5):
  s=sum(1<<i for i in c)
  if any((N[i]&s).bit_count()!=2 for i in c):continue
  bad=sum(1<<i for i in V if (N[i]&s).bit_count()<=1);tw=ALL^(s|bad)
  assert 5*(13*mass[bad]+6*mass[tw])>2*D
  assert 20*mass[ALL^s]>D or any(50*a[i]<9*D for i in c);cyc+=1
 for s in inds:
  T=ALL^(s|nbr(s))
  if not T:continue
  for z in [F(1,5),F(1,4),F(3,10),F(7,20),F(3,8)]:
   t=1/(25*(z-F(1,10)))
   assert mass[s]<z*D or mass[T]<t*D
 assert all(any(1000*mass[k]<h*D for k,h in pp) for pp in P)
 assert all(50*mass[ALL^S]>D for S in SUPPORTS)
 for I,j,A,B,C,T in motifs:
  for aa,bb,cc,dd in profiles:
   assert not(mass[A]>=aa*D and mass[B]>=bb*D and mass[C]>=cc*D and mass[T]>=dd*D and min(mass[A],mass[B])<=mass[C] and 2*mass[I]<=D<=2*mass[I|(1<<j)])
 best=None
 for I in range(65536):
  if 2*mass[I]>D:continue
  for j in vs(ALL^I):
   if 2*mass[I|(1<<j)]<D:continue
   cost=en[I]+(D-2*mass[I])*mass[I&N[j]]
   if best is None or cost<best[0]:best=(cost,I,j)
 return {'weights':list(map(str,w)),'denominator':D,'numerators':a,'max_independent_mass':str(F(max(mass[k] for k in inds),D)),'max_degree':str(F(max(mass[n] for n in N),D)),'ordinary_best':{'cost':str(F(best[0],D*D)),'I':best[1],'pivot':best[2]},'all_initial_and_region_exclusions_exactly_checked':True,'ordinary_counterexample':best[0]*25>D*D}
def child(q,conn):
 try:conn.send(solver(q))
 except BaseException as e:conn.send({'status':'error','error':repr(e)})
def bounded_solve(q):
 a,b=mp.Pipe();p=mp.Process(target=child,args=(q,b));p.start()
 if a.poll(24):r=a.recv();p.join(1)
 else:p.terminate();p.join();r={'status':'unknown','reason':'24-second external hard timeout'}
 if p.is_alive():p.terminate();p.join()
 return r

def cost_bound(t):
 a,b,c,d=t
 return 2*a*b+2*c*(F(1,2)-a-b-c-d)
def valid_threshold(t):
 a,b,c,d=t
 return min(t)>=0 and b<=c and a+b+2*c+d>=F(1,2) and cost_bound(t)<=F(1,25)
def contains(cut,w):
 I,j,A,B,C,D=cut['motif'];t=list(map(F,cut['thresholds']));mass=lambda S:sum(w[i] for i in vs(S))
 return all(mass(S)>=x for S,x in zip([A,B,C,D],t)) and mass(A)<=mass(C) and mass(I)<=F(1,2)<=mass(I)+w[j]
def verify_cut(cut):
 I,j,A,B,C,D=cut['motif'];t=list(map(F,cut['thresholds']))
 assert A|B|C|D==I and sum([A,B,C,D])==I and not I>>j&1 and I&N[j]==C
 assert not(A&nbr(A)) and not(B&nbr(B)) and not(nbr(C|D)&I) and valid_threshold(t)
 assert cost_bound(t)==F(cut['cost_upper'])
def cut_smt(cut):
 I,j,A,B,C,D=cut['motif'];aa,bb,cc,dd=map(F,cut['thresholds'])
 m=lambda S:plus([f'w{i}' for i in vs(S)]) if S else '0'
 clauses=[f'(< {m(A)} {qval(aa)})',f'(< {m(B)} {qval(bb)})',f'(< {m(C)} {qval(cc)})',f'(< {m(D)} {qval(dd)})',f'(> {m(A)} {m(C)})',f'(> (* 2 {m(I)}) 1)',f'(< (* 2 (+ {m(I)} w{j})) 1)']
 return '(assert (or '+' '.join(clauses)+'))'
def generate_cuts(w,motifs):
 mass=lambda S:sum(w[i] for i in vs(S));new=[];continuous=[]
 for I,j,AA,BB,C,D in motifs:
  if not mass(I)<=F(1,2)<=mass(I)+w[j]:continue
  for A,B in [(AA,BB),(BB,AA)]:
   a,b,c,d=map(mass,[A,B,C,D])
   if a>c:continue
   tstar=[a,min(b,c),c,d];critical=tstar[0]+tstar[1]+2*tstar[2]+tstar[3]-F(1,2)
   if not valid_threshold(tstar):continue
   continuous.append({'motif':[I,j,A,B,C,D],'cost':str(cost_bound(tstar)),'cost_gap':str(F(1,25)-cost_bound(tstar)),'critical_gap':str(critical),'order_gap':str(c-a)})
   candidate=None
   for den in [10,20,25,40,50,100,200,500,1000,2000,10000]:
    t=[F((z*den).numerator//(z*den).denominator,den) for z in tstar]
    if not valid_threshold(t):continue
    # Greedily lower thresholds while preserving the exact identity hypotheses.
    for k in [3,0,1,2]:
     while t[k]>=F(1,den):
      z=t[:];z[k]-=F(1,den)
      if not valid_threshold(z):break
      t=z
    candidate={'motif':[I,j,A,B,C,D],'thresholds':list(map(str,t)),'cost_upper':str(cost_bound(t)),'grid_denominator':den};break
   if candidate is None:
    candidate={'motif':[I,j,A,B,C,D],'thresholds':list(map(str,tstar)),'cost_upper':str(cost_bound(tstar)),'grid_denominator':None}
   verify_cut(candidate);assert contains(candidate,w);new.append(candidate)
 new.sort(key=lambda t:(t['grid_denominator'] is None,t['grid_denominator'] or 10**12,sum(map(F,t['thresholds'])),F(t['cost_upper']),t['motif']))
 return new[:24],continuous
def build_seed(P,motifs,profiles):
 defs=[];used={}
 def m(S):
  if not S:return '0'
  if S not in used:used[S]='u'+str(S);defs.append(f'(define-fun u{S} () Real '+plus([f'w{i}' for i in vs(S)])+')')
  return used[S]
 adds=[]
 for S in SUPPORTS:adds.append(f'(assert (> (* 50 {m(ALL^S)}) 1))')
 for I,j,A,B,C,D in motifs:
  for a,b,c,d in profiles:
   clauses=[f'(< {m(A)} {qval(a)})',f'(< {m(B)} {qval(b)})',f'(< {m(C)} {qval(c)})',f'(< {m(D)} {qval(d)})',f'(and (> {m(A)} {m(C)}) (> {m(B)} {m(C)}))',f'(> (* 2 {m(I)}) 1)',f'(< (* 2 (+ {m(I)} w{j})) 1)']
   adds.append('(assert (or '+' '.join(clauses)+'))')
 return global_query(P,18000).replace('(check-sat)','')+'\n'.join(defs+adds)+'\n'
def run(P):
 motifs=sorted({(I,j,min(A,B),max(A,B),C,D) for I,j,A,B,C,D in enumerate_motifs()})
 profiles=[list(map(F,p)) for p in PROFILES]
 assert len(motifs)==1840 and len(P)==62014 and len(SUPPORTS)==103
 assert all(valid_threshold(t) for t in profiles)
 base=build_seed(P,motifs,profiles);cuts=[];events=[];terminal='model_limit';start=time.monotonic()
 for it in range(12):
  q=base+'\n'.join(cut_smt(c) for c in cuts)+'\n(check-sat)\n';t=time.monotonic();r=bounded_solve(q)
  event={'iteration':it,'query_sha256':sha(q.encode()),'solver':r,'seconds':round(time.monotonic()-t,3),'prior_new_regions':len(cuts)};events.append(event)
  if r['status']!='sat':terminal=r['status'];print('ADAPTIVE_STEP='+json.dumps({'iteration':it,'status':terminal,'seconds':event['seconds'],'regions':len(cuts)}),flush=True);break
  w=parsed_model(r['rational_model']);event['exact_replay']=exact_audit(w,P,motifs,profiles,None)
  assert all(not contains(c,w) for c in cuts)
  if it==11:
   print('ADAPTIVE_STEP='+json.dumps({'iteration':it,'status':'final_uncovered_sat','regions':len(cuts),'ordinary_best':event['exact_replay']['ordinary_best'],'weights':list(map(str,w))}),flush=True);break
  new,continuous=generate_cuts(w,motifs)
  event['continuous_profiles']=continuous
  if not new:terminal='motif_family_gap';event['new_regions']=[]
  else:
   assert all(c not in cuts for c in new)
   event['new_regions']=new;cuts.extend(new)
  print('ADAPTIVE_STEP='+json.dumps({'iteration':it,'status':'sat_refined' if new else terminal,'seconds':event['seconds'],'new_regions':len(new),'total_regions':len(cuts),'continuous_profiles':len(continuous),'grid_denominators':sorted({c['grid_denominator'] for c in new if c['grid_denominator'] is not None}),'ordinary_best':event['exact_replay']['ordinary_best']}),flush=True)
  if not new:break
 receipt={'target_verified':False,'terminal':terminal,'elapsed':round(time.monotonic()-start,3),'scope':'Bounded original-domain LRA refinement. Every added region has a verified rational nonnegative-factor polynomial certificate; every SAT model is exactly replayed. No global proof is claimed. Final SAT model is retained without adding a region that excludes it.','conditional_assumptions':['103 complete-C5 deletion collars at outside mass<=1/50, pending kernel bridge at pilot time'],'baseline_bank_blob':'b319d89e3baeab95c2da19511fa62515c154dc83','seed_profiles':PROFILES,'seed_regions':9200,'new_regions':cuts,'events':events}

 # Exact symbolic elimination of the symmetric threshold family.
 def continuum_guard(m,w):
  I,j,A,B,C,D=m;mass=lambda S:sum(w[i] for i in vs(S));a,b,c,d=map(mass,[A,B,C,D])
  return c>=F(1,10) and d>=F(1,10) and all(z>=F(1,5) for z in [a+c,a+d,b+c,b+d]) and min(a,b)<=c and mass(I)<=F(1,2)<=mass(I)+w[j]
 def continuum_smt(m):
  I,j,A,B,C,D=m;sm=lambda S:plus([f'w{i}' for i in vs(S)]) if S else '0'
  a,b,c,d=map(sm,[A,B,C,D])
  cc=[f'(< {c} (/ 1 10))',f'(< {d} (/ 1 10))']+[f'(< (+ {x} {y}) (/ 1 5))' for x,y in [(a,c),(a,d),(b,c),(b,d)]]
  cc +=[f'(and (> {a} {c}) (> {b} {c}))',f'(> (* 2 {sm(I)}) 1)',f'(< (* 2 (+ {sm(I)} w{j})) 1)']
  return '(assert (or '+' '.join(cc)+'))'
 cont='\n'.join(continuum_smt(m) for m in motifs)
 maxI=[n for n in range(1,65536) if not(n&nbr(n)) and all(n>>i&1 or n&N[i] for i in V)]
 receipt['continuum_results']=[]
 for alpha in [None,F(7,20),F(9,25)]:
  extra='' if alpha is None else '\n'.join('(assert (<= '+plus([f'w{i}' for i in vs(n)])+' '+qval(alpha)+'))' for n in maxI)
  q=base+'\n'.join(cut_smt(c) for c in cuts)+'\n'+cont+'\n'+extra+'\n(check-sat)\n'
  t=time.monotonic();rr=bounded_solve(q);rr.update({'alpha':str(alpha),'query_sha256':sha(q.encode()),'elapsed':round(time.monotonic()-t,3)})
  if rr['status']=='sat':
   w=parsed_model(rr['rational_model']);rr['exact_replay']=exact_audit(w,P,motifs,profiles,alpha)
   assert all(not contains(c,w) for c in cuts)
   assert all(not continuum_guard(m,w) for m in motifs)
   _,contprof=generate_cuts(w,motifs);rr['asymmetric_continuous_profiles']=contprof
  receipt['continuum_results'].append(rr)
  print('CONTINUUM_RESULT='+json.dumps({'alpha':str(alpha),'status':rr['status'],'seconds':rr['elapsed'],'asymmetric_profiles':len(rr.get('asymmetric_continuous_profiles',[])),'ordinary_best':rr.get('exact_replay',{}).get('ordinary_best')}),flush=True)
 receipt['continuum_regions']=len(motifs)
 receipt['pending_lean_bridges']=['Generic four-aggregate cost identity and canonical-mask bridge','Symmetric min-selector lemma','Complete-C5 deletion collar']
 receipt['transport_note']='Replayed the bounded12-model experiment after the earlier plain receipt stream lost its initial chunks in a tool-runtime replacement; this receipt retains all exact models and regions, plus the subsequent symbolic-continuum pilot.'
 raw=json.dumps(receipt,indent=2)+'\n';gz=gzip.compress(raw.encode(),compresslevel=9,mtime=0);b64=base64.b64encode(gz).decode();chunks=[b64[i:i+8000] for i in range(0,len(b64),8000)]
 header={'raw_bytes':len(raw.encode()),'raw_sha256':sha(raw.encode()),'gzip_bytes':len(gz),'gzip_sha256':sha(gz),'chunks':len(chunks),'summary':{'terminal':terminal,'adaptive_models':sum('exact_replay'in e for e in events),'new_regions':len(cuts),'continuum_statuses':[(r['alpha'],r['status']) for r in receipt['continuum_results']]}}
 print('ARTIFACT_HEADER='+json.dumps(header),flush=True)
 while True:
  command=input()
  if command=='quit':break
  if command=='header':print('ARTIFACT_HEADER='+json.dumps(header),flush=True)
  elif command.startswith('get '):
   k=int(command[4:]);print('ARTIFACT_CHUNK='+json.dumps({'index':k,'data':chunks[k]}),flush=True)
  else:print('ARTIFACT_ERROR=expected header, get INDEX, or quit',flush=True)
 print('ARTIFACT_DONE',flush=True)

if __name__=='__main__':
 if sys.argv[1]=='--stdin-base64':
  settings=termios.tcgetattr(0);settings[3]&=~(termios.ECHO|termios.ICANON);termios.tcsetattr(0,termios.TCSANOW,settings)
  print('READY_FOR_BANK',flush=True);b=base64.b64decode(sys.stdin.read(int(sys.argv[2])))
 else:b=Path(sys.argv[1]).read_bytes()
 P=json.loads(gzip.decompress(b));run(P)
