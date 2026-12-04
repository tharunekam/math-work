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

def polygon(n):
 r=F(7071,25000);pts=[(r*(1-F(k,n)**2)/(1+F(k,n)**2),r*2*F(k,n)/(1+F(k,n)**2)) for k in range(n+1)];fs=[]
 assert pts[0]==(r,0) and pts[-1]==(0,r)
 for (x,y),(u,v) in zip(pts,pts[1:]):
  zz=[v-y,x-u,x*v-u*y];assert min(zz)>0
  dd=math.lcm(*[z.denominator for z in zz]);aa=[int(z*dd) for z in zz];gg=math.gcd(*aa);ff=[z//gg for z in aa];fs.append(ff)
  assert all(ff[0]*p+ff[1]*q<=ff[2] for p,q in pts)
 assert all(x*x+y*y==r*r<F(2,25) for x,y in pts)
 return {'n':n,'radius':str(r),'vertices':[[str(x),str(y)] for x,y in pts],'facets':fs}


def minimal_query(ms):
 sm=lambda S:plus([f'w{i}' for i in vs(S)]) if S else '0'
 rr=['(set-logic QF_LRA)',f'(set-option :timeout {ms})']+[f'(declare-const w{i} Real)' for i in V]
 def add(s):rr.append('(assert '+s+')')
 for i in V:add(f'(and (>= w{i} 0) (< (* 5 w{i}) 1))')
 add(f'(= {sm(ALL)} 1)');add(f'(<= (* 2 {sm(255)}) 1)');add(f'(<= {sm(38144)} {sm(27136)})')
 for i,j in [(8,9),(11,12),(9,14),(12,15)]:add(f'(> (+ w{i} w{j}) 0)')
 for S in range(1,65536):
  if not(S&nbr(S)) and all(S>>i&1 or S&N[i] for i in V):add(f'(< (* 5 {sm(S)}) 2)')
 add('(or '+' '.join(f'(> (* 40000 {sm(S)}) 13601)' for S in N)+')')
 for vv in itertools.combinations(V,5):
  C=sum(1<<i for i in vv)
  if any((N[i]&C).bit_count()!=2 for i in vv):continue
  bad=sum(1<<i for i in V if (N[i]&C).bit_count()<=1);tw=ALL^(C|bad)
  add(f'(> (* 5 (+ (* 13 {sm(bad)}) (* 6 {sm(tw)}))) 2)')
 return '\n'.join(rr)+'\n(check-sat)\n'
def minimal_audit(w,*unused):
 D=math.lcm(*[x.denominator for x in w]);a=[int(x*D) for x in w];mass=[0]*65536;en=[0]*65536
 for S in range(1,65536):
  bit=S&-S;i=bit.bit_length()-1;T=S^bit;mass[S]=mass[T]+a[i];en[S]=en[T]+2*a[i]*sum(a[j] for j in vs(T&N[i]))
 assert min(a)>=0 and sum(a)==D and all(5*x<D for x in a)
 assert 2*mass[255]<=D and mass[38144]<=mass[27136]
 assert all(a[i]+a[j]>0 for i,j in [(8,9),(11,12),(9,14),(12,15)])
 inds=[s for s in range(1,65536) if not(s&nbr(s))]
 assert all(5*mass[s]<2*D for s in inds) and 40000*max(mass[s] for s in N)>13601*D
 for vv in itertools.combinations(V,5):
  C=sum(1<<i for i in vv)
  if any((N[i]&C).bit_count()!=2 for i in vv):continue
  bad=sum(1<<i for i in V if (N[i]&C).bit_count()<=1);tw=ALL^(C|bad)
  assert 5*(13*mass[bad]+6*mass[tw])>2*D
 assert all(50*mass[ALL^s]>D for s in SUPPORTS)
 best=None
 for I in range(65536):
  if 2*mass[I]>D:continue
  for j in vs(ALL^I):
   if 2*(mass[I]+a[j])<D:continue
   q=en[I]+(D-2*mass[I])*mass[I&N[j]]
   if best is None or q<best[0]:best=(q,I,j)
 return {'weights':list(map(str,w)),'numerators':a,'denominator':D,'max_independent_mass':str(F(max(mass[s] for s in inds),D)),'max_degree':str(F(max(mass[s] for s in N),D)),'ordinary_best':{'cost':str(F(best[0],D*D)),'I':best[1],'pivot':best[2]},'all_minimal_initial_constraints_exactly_checked':True,'scope':'All Mantel, product-grid and older near-cycle disjunctions omitted initially; selected cells are checked separately.'}


nb=nbr
def original_audit(r):
 e=[x for x in r['events'] if 'exact_replay'in x][-1];w=list(map(F,e['exact_replay']['weights']));D=math.lcm(*[x.denominator for x in w]);a=[int(x*D) for x in w]
 mass=[0]*65536;en=[0]*65536
 for I in range(1,65536):
  bit=I&-I;i=bit.bit_length()-1;T=I^bit;mass[I]=mass[T]+a[i];en[I]=en[T]+2*a[i]*sum(a[j] for j in bits(T&N[i]))
 ind=[s for s in range(1,65536) if not(s&nb(s))]
 best=None;pair=None;count=0
 for I in range(65536):
  if 2*mass[I]>D:continue
  for j in bits(ALL^I):
   if 2*(mass[I]+a[j])<D:continue
   q=en[I]+(D-2*mass[I])*mass[I&N[j]];J=ALL^I^(1<<j)
   q2=en[J]+(D-2*mass[J])*mass[J&N[j]];count+=1
   if best is None or q<best[0]:best=(q,I,j)
   if pair is None or q+q2<pair[0]:pair=(q+q2,I,j,q,q2)
 assert 'ordinary_best' not in e['exact_replay'] or str(F(best[0],D*D))==e['exact_replay']['ordinary_best']['cost']
 old=[];newonly=[];prod=[]
 for A in ind:
  T=ALL^(A|nb(A))
  if 2*(mass[A]+mass[T])>=D:
   row=[A,T,str(F(mass[A],D)),str(F(mass[A]+mass[T],D))]
   if 50*mass[A]>=11*D:old.append(row)
   elif 25000*mass[A]>=5429*D:newonly.append(row)
  if 100*mass[A]*mass[T]-10*D*mass[T]>=4*D*D:prod.append([A,T,str(F(mass[A],D)),str(F(mass[T],D))])
 collar=sorted([(D-mass[S],S) for S in SUPPORTS]);pass
 cones=[]
 for I,j,A,B,C,T in MOTIFS:
  if not 2*mass[I]<=D<=2*(mass[I]+a[j]):continue
  u=mass[A]+mass[B];delta=abs(mass[A]-mass[B]);d=mass[T]
  if 10*d<D or 99*abs(5*u-D)>350*delta:continue
  bound=2*mass[A]*mass[B]+mass[C]*(D-2*mass[I])
  actual=en[I]+(D-2*mass[I])*mass[I&N[j]]
  assert actual<=bound and 25*bound<=D*D
  cones.append([str(F(bound,D*D)),I,j,A,B,C,T,str(F(u,D)),str(F(delta,D)),str(F(d,D)),str(F(actual,D*D))])
 cones.sort(key=lambda x:F(x[0]))
 brackets=[]
 for I,j,A,B,C,T in MOTIFS:
  if not 2*mass[I]<=D<=2*(mass[I]+a[j]):continue
  aa,bb,cc,dd=[mass[s] for s in [A,B,C,T]]
  if 10*dd>=D and min(aa,bb)<=cc<=max(aa,bb):
   bound=2*aa*bb+cc*(D-2*mass[I]);assert 25*bound<=D*D
   brackets.append([str(F(bound,D*D)),I,j,A,B,C,T])
 brackets.sort(key=lambda x:F(x[0]))
 Q=F(en[ALL],D*D);alpha=F(max(mass[S] for S in ind),D);deg=[F(mass[S],D) for S in N]
 return {'audit_input':'Current maximal-independent-set case SAT model','model_iteration':e['iteration'],'weight_denominator':D,'weight_numerators':a,'weights':list(map(str,w)),
 'original_linear_assumptions':{'normalized':sum(a)==D,'nonnegative':min(a)>=0,'independent_ceiling_strict':alpha<F(2,5),'alpha':str(alpha),'core_mass':str(F(mass[255],D)),'core_le_half':2*mass[255]<=D,'outer_balance_masses':[str(F(mass[S],D)) for S in [38144,27136]],'outer_balance':mass[38144]<=mass[27136],'positive_outer_pairs':[str(w[i]+w[j]) for i,j in [(8,9),(11,12),(9,14),(12,15)]]},
 'original_nonlinear_assumptions':{'ordered_Q':str(Q),'Q_density_25Q_gt_4':25*Q>4,'feasible_masks_checked':count,'ordinary_best':{'cost':str(F(best[0],D*D)),'I':best[1],'pivot':best[2]},'paired_best':{'cost':str(F(pair[0],D*D)),'I':pair[1],'pivot':pair[2],'first_half_Q':str(F(pair[3],D*D)),'second_half_Q':str(F(pair[4],D*D))},'hobs_all_paired_gt_2_25':25*pair[0]>2*D*D},
 'high_degree_guard':{'interpretation':'exists vertex with degree>13601/40000','degrees':list(map(str,deg)),'exists_high':any(40000*x>13601 for x in deg),'high_vertices':[i for i,x in enumerate(deg) if 40000*x>13601],'all_high':all(40000*x>13601 for x in deg)},
 'helper_checks':{'verified_Mantel_11_50_witnesses':old,'new_Mantel_5429_25000_only_witnesses':newonly,'true_anticomplete_product_witnesses':prod,'minimum_C5_deleted_mass':str(F(collar[0][0],D)),'minimum_C5_support':collar[0][1],'new_C5_1_40_witnesses':[[S,str(F(z,D))] for z,S in collar if 40*z<=D],'bracket_cone_count':len(brackets),'bracket_cone_examples':brackets[:3],'sharp_99_70_imbalance_cone_count':len(cones),'sharp_99_70_imbalance_cone_examples':cones[:3]},
 'scope':'This is an exact audit of an outer-linear-cover candidate, not a claimed counterexample or complete original-interior witness.'}



def parse(s):
 tok=re.findall(r'\(|\)|[^\s()]+',s);at=0
 def go():
  nonlocal at
  v=tok[at];at+=1
  if v!='(':return v
  a=[]
  while tok[at]!=')':a.append(go())
  at+=1;return a
 a=go();assert at==len(tok);return a
def emit(x):return x if isinstance(x,str) else '('+' '.join(map(emit,x))+')'
def affine(x):
 if isinstance(x,str):
  if re.fullmatch(r'w(?:[0-9]|1[0-5])',x):return {int(x[1:]):F(1)},F(0)
  return {},F(x)
 op=x[0]
 if op in ('+','-'):
  if op=='-' and len(x)==2:
   d,c=affine(x[1]);return {i:-v for i,v in d.items()},-c
  out={};v=F(0)
  for j,z in enumerate(x[1:]):
   d,c=affine(z);k=F(-1) if op=='-' and j else F(1);v+=k*c
   for i,b in d.items():out[i]=out.get(i,F(0))+k*b
  return {i:b for i,b in out.items() if b},v
 if op=='*':
  d,c={},F(1)
  for z in x[1:]:
   e,b=affine(z);assert not(d and e)
   if e:d={i:c*v for i,v in e.items()};c*=b
   else:d={i:b*v for i,v in d.items()};c*=b
  return d,c
 if op=='/':
  d,c=affine(x[1]);e,b=affine(x[2]);assert not e and b
  return {i:v/b for i,v in d.items()},c/b
 raise ValueError(x)
def clauses(e):
 if e[0]=='and':return sum((clauses(x) for x in e[1:]),[])
 if e[0]=='or':
  r=[[]]
  for x in e[1:]:r=[a+b for a in r for b in clauses(x)]
  return r
 return [[e]]
def row(e):
 op,l,r=e;d,c=affine(l);ee,b=affine(r);v=[d.get(i,F(0))-ee.get(i,F(0)) for i in V];rhs=b-c
 if op in ('>','>='):v=[-x for x in v];rhs=-rhs
 assert op in ('>','>=','<','<=','=')
 scale=max([F(1),abs(rhs),*[abs(x) for x in v]])
 return [x/scale for x in v]+[F(op in ('>','<'))],rhs/scale,op=='='
def check(e,w):
 if e[0]=='and':return all(check(x,w) for x in e[1:])
 if e[0]=='or':return any(check(x,w) for x in e[1:])
 op,l,r=e;d,c=affine(l);ee,b=affine(r);lhs=c+sum(v*w[i] for i,v in d.items());rhs=b+sum(v*w[i] for i,v in ee.items())
 return {'<':lhs<rhs,'<=':lhs<=rhs,'>':lhs>rhs,'>=':lhs>=rhs,'=':lhs==rhs}[op]

def coordinate_profile(w):
 G=1000;target=500;limit=40000;floors=[int((x*G).numerator//(x*G).denominator) for x in w];trials=[]
 def search(k):
  caps=[max(0,x-k) for x in floors]
  if sum(caps)<target:
   trials.append({'offset':k,'capacity_sum':sum(caps),'status':'insufficient_capacity'});return None
  mass=[0]*65536;en=[0]*65536
  for I in range(1,65536):
   bit=I&-I;i=bit.bit_length()-1;J=I^bit;mass[I]=mass[J]+caps[i];en[I]=en[J]+2*caps[i]*sum(caps[j] for j in vs(J&N[i]))
  best=None
  for I in range(65536):
   m=mass[I]
   if m>target:continue
   for j in vs(ALL^I):
    if not caps[j] or m+caps[j]<target:continue
    cost=en[I]+2*(target-m)*sum(caps[t] for t in vs(I&N[j]))
    if best is None or cost<best[0]:best=(cost,I,j,target-m)
  assert best is not None
  trials.append({'offset':k,'capacity_sum':sum(caps),'minimum_vertex_energy':best[0]})
  if best[0]>limit:return None
  energy,I,j,res=best;c=[caps[i] if I>>i&1 else res if i==j else 0 for i in V]
  assert sum(c)==target and all(F(c[i],G)<=w[i] for i in V)
  actual=sum(c[i]*c[j] for i in V for j in vs(N[i]));assert actual==energy<=limit
  margins=[w[i]-F(c[i],G) for i in V]
  return {'grid_denominator':G,'integer_vector':c,'sum':sum(c),'ordered_integer_energy':actual,'ordered_Q':str(F(actual,G*G)),'cost_gap':str(F(1,25)-F(actual,G*G)),'uniform_integer_offset':k,'minimum_positive_coordinate_margin':str(min(margins[i] for i in V if c[i]>0)),'coordinate_margins':list(map(str,margins)),'construction_mask_on_caps':I,'construction_pivot_on_caps':j,'scope':'Constant fractional half vector c/G, valid wherever coordinatewise c/G<=w. Construction mask refers to capacities, not to original weights; apply half_to_mask for the original ordinary witness.'}
 best=search(0)
 if best is None:return {'status':'no_grid_1000_profile_found','trials':trials}
 lo=0;hi=max(floors)+1
 while hi-lo>1:
  mid=(lo+hi)//2;trial=search(mid)
  if trial is None:hi=mid
  else:lo=mid;best=trial
 best['status']='verified_integer_profile';best['trials']=trials;return best

def rmat(a):
 from sympy import Matrix,Rational
 return Matrix([[Rational(x.numerator,x.denominator) for x in row] for row in a])
def exact_lp(selected,eq):
 import numpy as np
 from scipy.optimize import linprog
 from scipy.linalg import qr
 UP=[F(1,5)]*16+[F(1,20)]
 AA=[v for v,b in selected];BB=[b for v,b in selected];EE=[v for v,b in eq];EB=[b for v,b in eq]
 lp=linprog([0]*16+[-1],A_ub=np.array(AA,float),b_ub=np.array(BB,float),A_eq=np.array(EE,float),b_eq=np.array(EB,float),bounds=[(0,float(u)) for u in UP],method='highs')
 info={'lp_status':int(lp.status),'message':lp.message,'objective':None if lp.fun is None else float(lp.fun)}
 def valid(x):
  return x[16]>0 and all(0<=v<=u for v,u in zip(x,UP)) and all(sum(a*b for a,b in zip(v,x))==bb for v,bb in eq) and all(sum(a*b for a,b in zip(v,x))<=bb for v,bb in selected)
 if lp.success and lp.x[16]>1e-12:
  x=None
  for den in [1000000,1000000000]:
   xx=[F(float(z)).limit_denominator(den) for z in lp.x]
   if valid(xx):x=xx;break
  if x is None:
   nz=np.flatnonzero(lp.x>1e-10);acts=EE[:];rhs=EB[:]
   for v,b in selected:
    if abs(float(b)-np.dot(np.array(v,float),lp.x))<1e-8:acts.append(v);rhs.append(b)
   for i,u in enumerate(UP):
    if abs(lp.x[i]-float(u))<1e-8:acts.append([F(int(j==i)) for j in range(17)]);rhs.append(u)
   ar=np.array(acts,float)[:,nz];_,rr,piv=qr(ar.T,mode='economic',pivoting=True);ids=piv[:len(nz)]
   if np.linalg.matrix_rank(ar[ids])==len(nz):
    mat=rmat([[acts[k][i] for i in nz] for k in ids]);vec=rmat([[rhs[k]] for k in ids]);sol=mat.inv(method='DM')*vec;xx=[F(0)]*17
    for i,z in zip(nz,sol):xx[i]=F(int(z.p),int(z.q))
    if valid(xx):x=xx
  if x is not None:
   info['exact_margin']=str(x[16]);return x,info,None
 # Find and independently verify an exact dual. All non-strict closure rows include epsilon.
 allrows=selected[:]
 for i,u in enumerate(UP):
  allrows.append(([F(int(j==i)) for j in range(17)],u))
  allrows.append(([F(-int(j==i)) for j in range(17)],F(0)))
 def dual_reconstruct(values,target,extra_rhs):
  cand=[i for i,z in enumerate(values) if abs(z)>1e-9]
  cols=[(allrows[i][0]+([allrows[i][1]] if extra_rhs else [])) if i<len(allrows) else (eq[i-len(allrows)][0]+([eq[i-len(allrows)][1]] if extra_rhs else [])) for i in cand]
  if not cols:return None
  mat=rmat(list(map(list,zip(*cols))));vec=rmat([[v] for v in target])
  try:
   sol,pars=mat.gauss_jordan_solve(vec)
   if pars:sol=sol.subs({p:0 for p in pars})
  except ValueError:return None
  coeff=[F(0)]*len(values)
  for i,z in zip(cand,sol):
   if not z.is_Rational:return None
   coeff[i]=F(int(z.p),int(z.q))
  if any(coeff[i]<0 for i in range(len(allrows))):return None
  comb=[sum(coeff[i]*allrows[i][0][j] for i in range(len(allrows)))+sum(coeff[len(allrows)+i]*eq[i][0][j] for i in range(len(eq))) for j in range(17)]
  rhs=sum(coeff[i]*allrows[i][1] for i in range(len(allrows)))+sum(coeff[len(allrows)+i]*eq[i][1] for i in range(len(eq)))
  if comb!=target[:17]:return None
  if extra_rhs and rhs!=target[-1]:return None
  if not extra_rhs and rhs>0:return None
  return {'kind':'closure_contradiction' if extra_rhs else 'strict_margin_nonpositive','inequality_multipliers':[[i,str(coeff[i])] for i in range(len(allrows)) if coeff[i]],'equality_multipliers':[[i,str(coeff[len(allrows)+i])] for i in range(len(eq)) if coeff[len(allrows)+i]],'result_coefficients':list(map(str,comb)),'result_bound':str(rhs),'row_layout':'selected rows, then upper_i, lower_i for i=0..16; equalities separately','verified_exact':True}
 if lp.success:
  vals=list(-lp.ineqlin.marginals)
  for i in range(17):vals.extend([-lp.upper.marginals[i],lp.lower.marginals[i]])
  vals+=list(-lp.eqlin.marginals)
  cert=dual_reconstruct(vals,[F(int(i==16)) for i in range(17)],False)
  if cert:return None,info,cert
 if lp.status==2:
  cols=[v+[b] for v,b in allrows]+[v+[b] for v,b in eq]
  dl=linprog(np.zeros(len(cols)),A_eq=np.array(cols,float).T,b_eq=np.array([0]*17+[-1],float),bounds=[(0,None)]*len(allrows)+[(None,None)]*len(eq),method='highs')
  if dl.success:
   cert=dual_reconstruct(dl.x,[F(0)]*17+[F(-1)],True)
   if cert:return None,info,cert
 return None,info,None

def cap_exclusion(c):
 assert len(c)==16 and sum(c)==500 and sum(c[i]*c[j] for i in V for j in vs(N[i]))<=40000
 return ['or']+[['<',['*','1000',f'w{i}'],str(c[i])] for i in V if c[i]]
def profile_shape(c):
 S=sum(1<<i for i in V if c[i]);deg={i:(N[i]&S).bit_count() for i in vs(S)}
 iso=[i for i in vs(S) if deg[i]==0];noniso=[i for i in vs(S) if deg[i]]
 return {'support_mask':S,'support':vs(S),'induced_edges':[[i,j] for i in vs(S) for j in vs(N[i]&S) if i<j],'isolated_vertices':iso,'is_induced_C5_plus_isolated_vertices':len(noniso)==5 and all(deg[i]==2 for i in noniso)}



MOTIFS=[[344,14,8,64,256,16],[360,14,8,64,256,32],[376,14,8,64,256,48],[424,14,8,128,256,32],[432,14,16,128,256,32],[440,14,24,128,256,32],[464,14,16,128,256,64],[488,14,8,192,256,32],[496,14,16,128,256,96],[504,14,24,192,256,32],[579,15,2,64,512,1],[581,15,4,64,512,1],[583,15,6,64,512,1],[645,15,4,128,512,1],[646,15,4,128,512,2],[647,15,4,128,512,3],[706,15,2,64,512,128],[707,15,2,64,512,129],[709,15,4,192,512,1],[711,15,6,192,512,1],[1035,14,1,8,1024,2],[1037,14,1,8,1024,4],[1039,14,1,8,1024,6],[1045,14,1,16,1024,4],[1046,14,2,16,1024,4],[1047,14,3,16,1024,4],[1050,14,2,16,1024,8],[1053,14,1,24,1024,4],[1054,14,2,16,1024,12],[1055,14,3,24,1024,4],[1066,14,2,32,1024,8],[1068,14,4,32,1024,8],[1070,14,6,32,1024,8],[1076,14,4,32,1024,16],[1082,14,2,48,1024,8],[1084,14,4,32,1024,24],[1086,14,6,48,1024,8],[1290,12,2,256,8,1024],[1292,12,4,256,8,1024],[1294,12,6,256,8,1024],[1300,12,4,256,16,1024],[1308,12,4,256,24,1024],[1360,12,64,1024,16,256],[1376,12,64,1024,32,256],[1392,12,64,1024,48,256],[1440,12,128,1024,32,256],[1504,12,192,1024,32,256],[2136,15,8,64,2048,16],[2152,15,8,64,2048,32],[2168,15,8,64,2048,48],[2216,15,8,128,2048,32],[2224,15,16,128,2048,32],[2232,15,24,128,2048,32],[2256,15,16,128,2048,64],[2280,15,8,192,2048,32],[2288,15,16,128,2048,96],[2296,15,24,192,2048,32],[2376,14,8,64,256,2048],[2376,15,8,64,2048,256],[2392,14,8,64,256,2064],[2392,15,8,64,2048,272],[2408,14,8,64,256,2080],[2408,15,8,64,2048,288],[2424,14,8,64,256,2096],[2424,15,8,64,2048,304],[2440,14,8,128,256,2048],[2440,15,8,128,2048,256],[2448,14,16,128,256,2048],[2448,15,16,128,2048,256],[2456,14,24,128,256,2048],[2456,15,24,128,2048,256],[2472,14,8,128,256,2080],[2472,15,8,128,2048,288],[2480,14,16,128,256,2080],[2480,15,16,128,2048,288],[2488,14,24,128,256,2080],[2488,15,24,128,2048,288],[2504,14,8,192,256,2048],[2504,15,8,192,2048,256],[2512,14,16,128,256,2112],[2512,15,16,128,2048,320],[2520,14,24,192,256,2048],[2520,15,24,192,2048,256],[2536,14,8,192,256,2080],[2536,15,8,192,2048,288],[2544,14,16,128,256,2144],[2544,15,16,128,2048,352],[2552,14,24,192,256,2080],[2552,15,24,192,2048,288],[2625,13,1,2048,64,512],[2640,13,16,512,64,2048],[2656,13,32,512,64,2048],[2672,13,48,512,64,2048],[2689,13,1,2048,128,512],[2690,13,2,2048,128,512],[2691,13,3,2048,128,512],[2720,13,32,512,128,2048],[2753,13,1,2048,192,512],[2784,13,32,512,192,2048],[2880,12,256,512,2048,64],[2944,12,256,512,2048,128],[3008,12,256,512,2048,192],[3336,13,1024,2048,256,8],[3344,13,1024,2048,256,16],[3352,13,1024,2048,256,24],[3360,13,1024,2048,256,32],[3368,13,1024,2048,256,40],[3376,13,1024,2048,256,48],[3384,13,1024,2048,256,56],[4163,14,2,64,4096,1],[4165,14,4,64,4096,1],[4167,14,6,64,4096,1],[4229,14,4,128,4096,1],[4230,14,4,128,4096,2],[4231,14,4,128,4096,3],[4290,14,2,64,4096,128],[4291,14,2,64,4096,129],[4293,14,4,192,4096,1],[4295,14,6,192,4096,1],[4417,10,1,256,64,4096],[4432,10,16,4096,64,256],[4448,10,32,4096,64,256],[4464,10,48,4096,64,256],[4481,10,1,256,128,4096],[4482,10,2,256,128,4096],[4483,10,3,256,128,4096],[4512,10,32,4096,128,256],[4545,10,1,256,192,4096],[4576,10,32,4096,192,256],[4674,14,2,64,4096,512],[4674,15,2,64,512,4096],[4675,14,2,64,4096,513],[4675,15,2,64,512,4097],[4676,14,4,64,4096,512],[4676,15,4,64,512,4096],[4677,14,4,64,4096,513],[4677,15,4,64,512,4097],[4678,14,6,64,4096,512],[4678,15,6,64,512,4096],[4679,14,6,64,4096,513],[4679,15,6,64,512,4097],[4740,14,4,128,4096,512],[4740,15,4,128,512,4096],[4741,14,4,128,4096,513],[4741,15,4,128,512,4097],[4742,14,4,128,4096,514],[4742,15,4,128,512,4098],[4743,14,4,128,4096,515],[4743,15,4,128,512,4099],[4802,14,2,64,4096,640],[4802,15,2,64,512,4224],[4803,14,2,64,4096,641],[4803,15,2,64,512,4225],[4804,14,4,192,4096,512],[4804,15,4,192,512,4096],[4805,14,4,192,4096,513],[4805,15,4,192,512,4097],[4806,14,6,192,4096,512],[4806,15,6,192,512,4096],[4807,14,6,192,4096,513],[4807,15,6,192,512,4097],[4928,11,256,512,4096,64],[4992,11,256,512,4096,128],[5056,11,256,512,4096,192],[5130,8,8,4096,2,1024],[5132,8,8,4096,4,1024],[5134,8,8,4096,6,1024],[5140,8,16,4096,4,1024],[5148,8,24,4096,4,1024],[5185,8,64,1024,1,4096],[5249,8,128,1024,1,4096],[5250,8,128,1024,2,4096],[5251,8,128,1024,3,4096],[5313,8,192,1024,1,4096],[5377,6,1,256,1024,4096],[5377,7,1,256,1024,4096],[5378,3,2,256,4096,1024],[5378,7,2,256,1024,4096],[5379,7,3,256,1024,4096],[5380,3,4,256,4096,1024],[5380,4,4,256,4096,1024],[5382,3,6,256,4096,1024],[5384,1,8,4096,256,1024],[5384,2,8,4096,256,1024],[5392,2,16,4096,256,1024],[5392,6,16,4096,1024,256],[5400,2,24,4096,256,1024],[5408,6,32,4096,1024,256],[5408,7,32,4096,1024,256],[5424,6,48,4096,1024,256],[5440,0,64,1024,256,4096],[5440,4,64,1024,4096,256],[5440,5,64,1024,4096,256],[5504,0,128,1024,256,4096],[5504,1,128,1024,256,4096],[5504,5,128,1024,4096,256],[5568,0,192,1024,256,4096],[5568,5,192,1024,4096,256],[5633,13,512,1024,4096,1],[5634,13,512,1024,4096,2],[5635,13,512,1024,4096,3],[5636,13,512,1024,4096,4],[5637,13,512,1024,4096,5],[5638,13,512,1024,4096,6],[5639,13,512,1024,4096,7],[6464,9,2048,4096,256,64],[6528,9,2048,4096,256,128],[6592,9,2048,4096,256,192],[6720,8,2048,4096,512,64],[6784,8,2048,4096,512,128],[6848,8,2048,4096,512,192],[8203,15,1,8,8192,2],[8205,15,1,8,8192,4],[8207,15,1,8,8192,6],[8213,15,1,16,8192,4],[8214,15,2,16,8192,4],[8215,15,3,16,8192,4],[8218,15,2,16,8192,8],[8221,15,1,24,8192,4],[8222,15,2,16,8192,12],[8223,15,3,24,8192,4],[8234,15,2,32,8192,8],[8236,15,4,32,8192,8],[8238,15,6,32,8192,8],[8244,15,4,32,8192,16],[8250,15,2,48,8192,8],[8252,15,4,32,8192,24],[8254,15,6,48,8192,8],[8714,11,8,512,2,8192],[8716,11,8,512,4,8192],[8718,11,8,512,6,8192],[8724,11,16,512,4,8192],[8732,11,24,512,4,8192],[8769,11,64,8192,1,512],[8833,11,128,8192,1,512],[8834,11,128,8192,2,512],[8835,11,128,8192,3,512],[8897,11,192,8192,1,512],[9225,14,1,8,1024,8192],[9225,15,1,8,8192,1024],[9227,14,1,8,1024,8194],[9227,15,1,8,8192,1026],[9229,14,1,8,1024,8196],[9229,15,1,8,8192,1028],[9231,14,1,8,1024,8198],[9231,15,1,8,8192,1030],[9233,14,1,16,1024,8192],[9233,15,1,16,8192,1024],[9234,14,2,16,1024,8192],[9234,15,2,16,8192,1024],[9235,14,3,16,1024,8192],[9235,15,3,16,8192,1024],[9237,14,1,16,1024,8196],[9237,15,1,16,8192,1028],[9238,14,2,16,1024,8196],[9238,15,2,16,8192,1028],[9239,14,3,16,1024,8196],[9239,15,3,16,8192,1028],[9241,14,1,24,1024,8192],[9241,15,1,24,8192,1024],[9242,14,2,16,1024,8200],[9242,15,2,16,8192,1032],[9243,14,3,24,1024,8192],[9243,15,3,24,8192,1024],[9245,14,1,24,1024,8196],[9245,15,1,24,8192,1028],[9246,14,2,16,1024,8204],[9246,15,2,16,8192,1036],[9247,14,3,24,1024,8196],[9247,15,3,24,8192,1028],[9249,14,1,32,1024,8192],[9249,15,1,32,8192,1024],[9250,14,2,32,1024,8192],[9250,15,2,32,8192,1024],[9251,14,3,32,1024,8192],[9251,15,3,32,8192,1024],[9252,14,4,32,1024,8192],[9252,15,4,32,8192,1024],[9253,14,5,32,1024,8192],[9253,15,5,32,8192,1024],[9254,14,6,32,1024,8192],[9254,15,6,32,8192,1024],[9255,14,7,32,1024,8192],[9255,15,7,32,8192,1024],[9257,14,1,40,1024,8192],[9257,15,1,40,8192,1024],[9258,14,2,32,1024,8200],[9258,15,2,32,8192,1032],[9259,14,3,40,1024,8192],[9259,15,3,40,8192,1024],[9260,14,4,32,1024,8200],[9260,15,4,32,8192,1032],[9261,14,5,40,1024,8192],[9261,15,5,40,8192,1024],[9262,14,6,32,1024,8200],[9262,15,6,32,8192,1032],[9263,14,7,40,1024,8192],[9263,15,7,40,8192,1024],[9265,14,1,48,1024,8192],[9265,15,1,48,8192,1024],[9266,14,2,48,1024,8192],[9266,15,2,48,8192,1024],[9267,14,3,48,1024,8192],[9267,15,3,48,8192,1024],[9268,14,4,32,1024,8208],[9268,15,4,32,8192,1040],[9269,14,5,48,1024,8192],[9269,15,5,48,8192,1024],[9270,14,6,48,1024,8192],[9270,15,6,48,8192,1024],[9271,14,7,48,1024,8192],[9271,15,7,48,8192,1024],[9273,14,1,56,1024,8192],[9273,15,1,56,8192,1024],[9274,14,2,48,1024,8200],[9274,15,2,48,8192,1032],[9275,14,3,56,1024,8192],[9275,15,3,56,8192,1024],[9276,14,4,32,1024,8216],[9276,15,4,32,8192,1048],[9277,14,5,56,1024,8192],[9277,15,5,56,8192,1024],[9278,14,6,48,1024,8200],[9278,15,6,48,8192,1032],[9279,14,7,56,1024,8192],[9279,15,7,56,8192,1024],[9480,11,256,8192,1024,8],[9488,11,256,8192,1024,16],[9496,11,256,8192,1024,24],[9504,11,256,8192,1024,32],[9512,11,256,8192,1024,40],[9520,11,256,8192,1024,48],[9528,11,256,8192,1024,56],[9729,12,512,1024,8192,1],[9730,12,512,1024,8192,2],[9731,12,512,1024,8192,3],[9732,12,512,1024,8192,4],[9733,12,512,1024,8192,5],[9734,12,512,1024,8192,6],[9735,12,512,1024,8192,7],[10250,9,2,2048,8,8192],[10252,9,4,2048,8,8192],[10254,9,6,2048,8,8192],[10260,9,4,2048,16,8192],[10268,9,4,2048,24,8192],[10320,9,64,8192,16,2048],[10336,9,64,8192,32,2048],[10352,9,64,8192,48,2048],[10400,9,128,8192,32,2048],[10464,9,192,8192,32,2048],[10504,10,256,8192,2048,8],[10512,10,256,8192,2048,16],[10520,10,256,8192,2048,24],[10528,10,256,8192,2048,32],[10536,10,256,8192,2048,40],[10544,10,256,8192,2048,48],[10552,10,256,8192,2048,56],[10753,6,1,2048,8192,512],[10753,7,1,2048,8192,512],[10754,3,2,2048,512,8192],[10754,7,2,2048,8192,512],[10755,7,3,2048,8192,512],[10756,3,4,2048,512,8192],[10756,4,4,2048,512,8192],[10758,3,6,2048,512,8192],[10760,1,8,512,2048,8192],[10760,2,8,512,2048,8192],[10768,2,16,512,2048,8192],[10768,6,16,512,8192,2048],[10776,2,24,512,2048,8192],[10784,6,32,512,8192,2048],[10784,7,32,512,8192,2048],[10800,6,48,512,8192,2048],[10816,0,64,8192,2048,512],[10816,4,64,8192,512,2048],[10816,5,64,8192,512,2048],[10880,0,128,8192,2048,512],[10880,1,128,8192,2048,512],[10880,5,128,8192,512,2048],[10944,0,192,8192,2048,512],[10944,5,192,8192,512,2048],[11272,8,1024,2048,8192,8],[11280,8,1024,2048,8192,16],[11288,8,1024,2048,8192,24],[11296,8,1024,2048,8192,32],[11304,8,1024,2048,8192,40],[11312,8,1024,2048,8192,48],[11320,8,1024,2048,8192,56],[12801,10,4096,8192,512,1],[12802,10,4096,8192,512,2],[12803,10,4096,8192,512,3],[12804,10,4096,8192,512,4],[12805,10,4096,8192,512,5],[12806,10,4096,8192,512,6],[12807,10,4096,8192,512,7],[13313,9,4096,8192,1024,1],[13314,9,4096,8192,1024,2],[13315,9,4096,8192,1024,3],[13316,9,4096,8192,1024,4],[13317,9,4096,8192,1024,5],[13318,9,4096,8192,1024,6],[13319,9,4096,8192,1024,7],[16395,10,1,8,16384,2],[16395,15,1,8,16384,2],[16397,10,1,8,16384,4],[16397,15,1,8,16384,4],[16399,10,1,8,16384,6],[16399,15,1,8,16384,6],[16405,6,1,16,4,16384],[16405,10,1,16,16384,4],[16405,15,1,16,16384,4],[16406,10,2,16,16384,4],[16406,15,2,16,16384,4],[16407,10,3,16,16384,4],[16407,15,3,16,16384,4],[16410,10,2,16,16384,8],[16410,15,2,16,16384,8],[16413,10,1,24,16384,4],[16413,15,1,24,16384,4],[16414,10,2,16,16384,12],[16414,15,2,16,16384,12],[16415,10,3,24,16384,4],[16415,15,3,24,16384,4],[16426,7,2,32,8,16384],[16426,10,2,32,16384,8],[16426,15,2,32,16384,8],[16428,10,4,32,16384,8],[16428,15,4,32,16384,8],[16430,10,6,32,16384,8],[16430,15,6,32,16384,8],[16436,10,4,32,16384,16],[16436,15,4,32,16384,16],[16442,10,2,48,16384,8],[16442,15,2,48,16384,8],[16444,10,4,32,16384,24],[16444,15,4,32,16384,24],[16446,10,6,48,16384,8],[16446,15,6,48,16384,8],[16451,12,2,64,16384,1],[16451,15,2,64,16384,1],[16453,4,4,64,1,16384],[16453,12,4,64,16384,1],[16453,15,4,64,16384,1],[16455,12,6,64,16384,1],[16455,15,6,64,16384,1],[16465,2,1,16,64,16384],[16465,13,1,16,64,16384],[16465,15,1,16,16384,64],[16468,0,4,64,16,16384],[16468,9,4,64,16,16384],[16468,15,4,64,16384,16],[16472,8,8,64,16384,16],[16472,15,8,64,16384,16],[16476,15,12,64,16384,16],[16481,13,1,32,64,16384],[16481,15,1,32,16384,64],[16488,8,8,64,16384,32],[16488,15,8,64,16384,32],[16497,13,1,48,64,16384],[16497,15,1,48,16384,64],[16500,15,4,96,16384,16],[16504,8,8,64,16384,48],[16504,15,8,64,16384,48],[16508,15,12,96,16384,16],[16517,12,4,128,16384,1],[16517,15,4,128,16384,1],[16518,12,4,128,16384,2],[16518,15,4,128,16384,2],[16519,12,4,128,16384,3],[16519,15,4,128,16384,3],[16522,5,8,128,2,16384],[16522,11,8,128,2,16384],[16522,15,8,128,16384,2],[16523,15,8,129,16384,2],[16526,15,12,128,16384,2],[16527,15,12,129,16384,2],[16545,13,1,32,128,16384],[16545,15,1,32,16384,128],[16546,3,2,32,128,16384],[16546,13,2,32,128,16384],[16546,15,2,32,16384,128],[16547,13,3,32,128,16384],[16547,15,3,32,16384,128],[16552,1,8,128,32,16384],[16552,8,8,128,16384,32],[16552,15,8,128,16384,32],[16560,8,16,128,16384,32],[16560,15,16,128,16384,32],[16568,8,24,128,16384,32],[16568,15,24,128,16384,32],[16578,12,2,64,16384,128],[16578,15,2,64,16384,128],[16579,12,2,64,16384,129],[16579,15,2,64,16384,129],[16581,12,4,192,16384,1],[16581,15,4,192,16384,1],[16583,12,6,192,16384,1],[16583,15,6,192,16384,1],[16592,8,16,128,16384,64],[16592,15,16,128,16384,64],[16593,15,16,129,16384,64],[16609,13,1,32,192,16384],[16609,15,1,32,16384,192],[16610,15,2,96,16384,128],[16611,15,3,96,16384,128],[16616,8,8,192,16384,32],[16616,15,8,192,16384,32],[16624,8,16,128,16384,96],[16624,15,16,128,16384,96],[16625,15,48,129,16384,64],[16632,8,24,192,16384,32],[16632,15,24,192,16384,32],[16664,6,256,16384,8,16],[16680,6,256,16384,8,32],[16680,7,256,16384,8,32],[16688,7,256,16384,16,32],[16696,6,256,16384,8,48],[16696,7,256,16384,24,32],[16720,3,256,16384,64,16],[16720,7,256,16384,16,64],[16736,3,256,16384,64,32],[16752,3,256,16384,64,48],[16752,7,256,16384,16,96],[16800,3,256,16384,128,32],[16800,4,256,16384,128,32],[16832,4,256,16384,128,64],[16864,3,256,16384,192,32],[16864,4,256,16384,128,96],[16906,11,8,512,2,16384],[16908,11,8,512,4,16384],[16910,11,8,512,6,16384],[16916,6,16,512,4,16384],[16916,11,16,512,4,16384],[16917,6,16,513,4,16384],[16924,11,24,512,4,16384],[16962,12,2,64,16384,512],[16963,12,2,64,16384,513],[16963,15,2,64,16896,1],[16964,4,4,64,512,16384],[16964,12,4,64,16384,512],[16965,4,4,64,513,16384],[16965,12,4,64,16384,513],[16965,15,4,64,16896,1],[16966,12,6,64,16384,512],[16967,12,6,64,16384,513],[16967,15,6,64,16896,1],[16976,2,16,512,64,16384],[16976,13,16,512,64,16384],[16977,2,16,513,64,16384],[16977,13,16,513,64,16384],[16992,13,32,512,64,16384],[16993,13,32,513,64,16384],[17008,13,48,512,64,16384],[17009,13,48,513,64,16384],[17028,12,4,128,16384,512],[17029,12,4,128,16384,513],[17029,15,4,128,16896,1],[17030,12,4,128,16384,514],[17030,15,4,128,16896,2],[17031,12,4,128,16384,515],[17031,15,4,128,16896,3],[17034,11,8,640,2,16384],[17056,13,32,512,128,16384],[17057,13,32,513,128,16384],[17058,13,32,514,128,16384],[17059,13,32,515,128,16384],[17090,12,2,64,16384,640],[17090,15,2,64,16896,128],[17091,12,2,64,16384,641],[17091,15,2,64,16896,129],[17092,12,4,192,16384,512],[17093,12,4,192,16384,513],[17093,15,4,192,16896,1],[17094,12,6,192,16384,512],[17095,12,6,192,16384,513],[17095,15,6,192,16896,1],[17120,13,32,512,192,16384],[17121,13,32,513,192,16384],[17411,3,1024,16384,1,2],[17413,3,1024,16384,1,4],[17413,4,1024,16384,1,4],[17414,4,1024,16384,2,4],[17415,3,1024,16384,1,6],[17415,4,1024,16384,3,4],[17418,0,1024,16384,8,2],[17418,4,1024,16384,2,8],[17418,5,1024,16384,2,8],[17420,0,1024,16384,8,4],[17420,5,1024,16384,4,8],[17422,0,1024,16384,8,6],[17422,4,1024,16384,2,12],[17422,5,1024,16384,6,8],[17428,0,1024,16384,16,4],[17428,1,1024,16384,16,4],[17428,5,1024,16384,4,16],[17432,1,1024,16384,16,8],[17436,0,1024,16384,24,4],[17436,1,1024,16384,16,12],[17436,5,1024,16384,4,24],[17448,1,1024,16384,32,8],[17448,2,1024,16384,32,8],[17456,2,1024,16384,32,16],[17464,1,1024,16384,48,8],[17464,2,1024,16384,32,24],[18442,7,2,2048,8,16384],[18442,9,2,2048,8,16384],[18444,9,4,2048,8,16384],[18446,9,6,2048,8,16384],[18452,9,4,2048,16,16384],[18460,9,4,2048,24,16384],[18474,7,2,2080,8,16384],[18497,13,1,2048,64,16384],[18504,8,8,64,16384,2048],[18513,13,1,2064,64,16384],[18516,9,4,2112,16,16384],[18520,8,8,64,16384,2064],[18520,15,8,64,18432,16],[18529,13,1,2080,64,16384],[18536,8,8,64,16384,2080],[18536,15,8,64,18432,32],[18545,13,1,2096,64,16384],[18552,8,8,64,16384,2096],[18552,15,8,64,18432,48],[18561,13,1,2048,128,16384],[18562,3,2,2048,128,16384],[18562,13,2,2048,128,16384],[18563,13,3,2048,128,16384],[18568,1,8,128,2048,16384],[18568,8,8,128,16384,2048],[18576,8,16,128,16384,2048],[18584,8,24,128,16384,2048],[18593,13,1,2080,128,16384],[18594,3,2,2080,128,16384],[18594,13,2,2080,128,16384],[18595,13,3,2080,128,16384],[18600,1,8,128,2080,16384],[18600,8,8,128,16384,2080],[18600,15,8,128,18432,32],[18608,8,16,128,16384,2080],[18608,15,16,128,18432,32],[18616,8,24,128,16384,2080],[18616,15,24,128,18432,32],[18625,13,1,2048,192,16384],[18632,8,8,192,16384,2048],[18640,8,16,128,16384,2112],[18640,15,16,128,18432,64],[18648,8,24,192,16384,2048],[18657,13,1,2080,192,16384],[18664,8,8,192,16384,2080],[18664,15,8,192,18432,32],[18672,8,16,128,16384,2144],[18672,15,16,128,18432,96],[18680,8,24,192,16384,2080],[18680,15,24,192,18432,32],[18696,6,256,16384,8,2048],[18696,7,256,16384,8,2048],[18704,7,256,16384,16,2048],[18712,6,256,16384,8,2064],[18712,7,256,16384,24,2048],[18728,6,256,16384,8,2080],[18728,7,256,16384,8,2080],[18736,7,256,16384,16,2080],[18744,6,256,16384,8,2096],[18744,7,256,16384,24,2080],[18752,3,256,16384,64,2048],[18768,3,256,16384,64,2064],[18768,7,256,16384,16,2112],[18784,3,256,16384,64,2080],[18800,3,256,16384,64,2096],[18800,7,256,16384,16,2144],[18816,3,256,16384,128,2048],[18816,4,256,16384,128,2048],[18848,3,256,16384,128,2080],[18848,4,256,16384,128,2080],[18880,3,256,16384,192,2048],[18880,4,256,16384,128,2112],[18912,3,256,16384,192,2080],[18912,4,256,16384,128,2144],[18946,3,2,2048,512,16384],[18948,3,4,2048,512,16384],[18948,4,4,2048,512,16384],[18950,3,6,2048,512,16384],[18952,1,8,512,2048,16384],[18952,2,8,512,2048,16384],[18960,2,16,512,2048,16384],[18968,2,24,512,2048,16384],[19009,13,1,2048,64,16896],[19012,4,4,2112,512,16384],[19024,2,16,512,2112,16384],[19024,13,16,512,64,18432],[19025,13,513,2064,64,16384],[19040,13,32,512,64,18432],[19041,13,513,2080,64,16384],[19056,13,48,512,64,18432],[19057,13,513,2096,64,16384],[19073,13,1,2048,128,16896],[19074,3,2,2048,640,16384],[19074,13,2,2048,128,16896],[19075,13,3,2048,128,16896],[19080,1,8,640,2048,16384],[19104,13,32,512,128,18432],[19105,13,513,2080,128,16384],[19106,13,514,2080,128,16384],[19107,13,515,2080,128,16384],[19137,13,1,2048,192,16896],[19168,13,32,512,192,18432],[19169,13,513,2080,192,16384],[20483,6,4096,16384,2,1],[20485,6,4096,16384,4,1],[20485,7,4096,16384,4,1],[20486,7,4096,16384,4,2],[20487,6,4096,16384,6,1],[20487,7,4096,16384,4,3],[20545,1,4096,16384,64,1],[20545,2,4096,16384,64,1],[20609,2,4096,16384,128,1],[20610,2,4096,16384,128,2],[20610,6,4096,16384,2,128],[20611,2,4096,16384,128,3],[20611,6,4096,16384,2,129],[20672,1,4096,16384,64,128],[20673,1,4096,16384,64,129],[20673,2,4096,16384,192,1],[20994,6,4096,16384,2,512],[20995,6,4096,16384,2,513],[20996,6,4096,16384,4,512],[20996,7,4096,16384,4,512],[20997,6,4096,16384,4,513],[20997,7,4096,16384,4,513],[20998,6,4096,16384,6,512],[20998,7,4096,16384,4,514],[20999,6,4096,16384,6,513],[20999,7,4096,16384,4,515],[21056,1,4096,16384,64,512],[21056,2,4096,16384,64,512],[21057,1,4096,16384,64,513],[21057,2,4096,16384,64,513],[21120,2,4096,16384,128,512],[21121,2,4096,16384,128,513],[21122,2,4096,16384,128,514],[21122,6,4096,16384,2,640],[21123,2,4096,16384,128,515],[21123,6,4096,16384,2,641],[21184,1,4096,16384,64,640],[21184,2,4096,16384,192,512],[21185,1,4096,16384,64,641],[21185,2,4096,16384,192,513],[24585,10,1,8,16384,8192],[24587,10,1,8,16384,8194],[24587,15,1,8,24576,2],[24589,10,1,8,16384,8196],[24589,15,1,8,24576,4],[24591,10,1,8,16384,8198],[24591,15,1,8,24576,6],[24593,6,1,16,8192,16384],[24593,10,1,16,16384,8192],[24594,10,2,16,16384,8192],[24595,10,3,16,16384,8192],[24597,6,1,16,8196,16384],[24597,10,1,16,16384,8196],[24597,15,1,16,24576,4],[24598,10,2,16,16384,8196],[24598,15,2,16,24576,4],[24599,10,3,16,16384,8196],[24599,15,3,16,24576,4],[24601,10,1,24,16384,8192],[24602,10,2,16,16384,8200],[24602,15,2,16,24576,8],[24603,10,3,24,16384,8192],[24605,10,1,24,16384,8196],[24605,15,1,24,24576,4],[24606,10,2,16,16384,8204],[24606,15,2,16,24576,12],[24607,10,3,24,16384,8196],[24607,15,3,24,24576,4],[24609,6,1,32,8192,16384],[24609,7,1,32,8192,16384],[24609,10,1,32,16384,8192],[24610,7,2,32,8192,16384],[24610,10,2,32,16384,8192],[24611,7,3,32,8192,16384],[24611,10,3,32,16384,8192],[24612,10,4,32,16384,8192],[24613,10,5,32,16384,8192],[24614,10,6,32,16384,8192],[24615,10,7,32,16384,8192],[24617,10,1,40,16384,8192],[24618,7,2,32,8200,16384],[24618,10,2,32,16384,8200],[24618,15,2,32,24576,8],[24619,10,3,40,16384,8192],[24620,10,4,32,16384,8200],[24620,15,4,32,24576,8],[24621,10,5,40,16384,8192],[24622,10,6,32,16384,8200],[24622,15,6,32,24576,8],[24623,10,7,40,16384,8192],[24625,6,1,48,8192,16384],[24625,10,1,48,16384,8192],[24626,10,2,48,16384,8192],[24627,10,3,48,16384,8192],[24628,10,4,32,16384,8208],[24628,15,4,32,24576,16],[24629,10,5,48,16384,8192],[24630,10,6,48,16384,8192],[24631,10,7,48,16384,8192],[24633,10,1,56,16384,8192],[24634,10,2,48,16384,8200],[24634,15,2,48,24576,8],[24635,10,3,56,16384,8192],[24636,10,4,32,16384,8216],[24636,15,4,32,24576,24],[24637,10,5,56,16384,8192],[24638,10,6,48,16384,8200],[24638,15,6,48,24576,8],[24639,10,7,56,16384,8192],[24641,4,64,8192,1,16384],[24641,5,64,8192,1,16384],[24641,11,64,8192,1,16384],[24645,4,64,8196,1,16384],[24656,0,64,8192,16,16384],[24656,9,64,8192,16,16384],[24660,0,64,8196,16,16384],[24660,9,64,8196,16,16384],[24672,0,64,8192,32,16384],[24672,9,64,8192,32,16384],[24688,0,64,8192,48,16384],[24688,9,64,8192,48,16384],[24705,5,128,8192,1,16384],[24705,11,128,8192,1,16384],[24706,5,128,8192,2,16384],[24706,11,128,8192,2,16384],[24707,5,128,8192,3,16384],[24707,11,128,8192,3,16384],[24714,5,128,8200,2,16384],[24714,11,128,8200,2,16384],[24736,0,128,8192,32,16384],[24736,1,128,8192,32,16384],[24736,9,128,8192,32,16384],[24744,1,128,8200,32,16384],[24769,5,192,8192,1,16384],[24769,11,192,8192,1,16384],[24800,0,192,8192,32,16384],[24800,9,192,8192,32,16384],[25098,11,8,512,2,24576],[25100,11,8,512,4,24576],[25102,11,8,512,6,24576],[25104,6,16,512,8192,16384],[25105,6,16,513,8192,16384],[25108,6,16,512,8196,16384],[25108,11,16,512,4,24576],[25109,6,16,513,8196,16384],[25116,11,24,512,4,24576],[25120,6,32,512,8192,16384],[25120,7,32,512,8192,16384],[25121,6,32,513,8192,16384],[25121,7,32,513,8192,16384],[25122,7,32,514,8192,16384],[25123,7,32,515,8192,16384],[25136,6,48,512,8192,16384],[25137,6,48,513,8192,16384],[25152,4,64,8192,512,16384],[25152,5,64,8192,512,16384],[25153,4,64,8192,513,16384],[25153,5,64,8192,513,16384],[25153,11,64,8192,1,16896],[25156,4,64,8196,512,16384],[25157,4,64,8196,513,16384],[25216,5,128,8192,512,16384],[25217,5,128,8192,513,16384],[25217,11,128,8192,1,16896],[25218,5,128,8192,514,16384],[25218,11,128,8192,2,16896],[25219,5,128,8192,515,16384],[25219,11,128,8192,3,16896],[25226,11,640,8200,2,16384],[25280,5,192,8192,512,16384],[25281,5,192,8192,513,16384],[25281,11,192,8192,1,16896],[25601,3,1024,16384,1,8192],[25601,4,1024,16384,1,8192],[25601,5,1024,16384,1,8192],[25602,4,1024,16384,2,8192],[25602,5,1024,16384,2,8192],[25603,3,1024,16384,1,8194],[25603,4,1024,16384,3,8192],[25603,5,1024,16384,3,8192],[25604,5,1024,16384,4,8192],[25605,3,1024,16384,1,8196],[25605,4,1024,16384,1,8196],[25605,5,1024,16384,5,8192],[25606,4,1024,16384,2,8196],[25606,5,1024,16384,6,8192],[25607,3,1024,16384,1,8198],[25607,4,1024,16384,3,8196],[25607,5,1024,16384,7,8192],[25608,0,1024,16384,8,8192],[25610,0,1024,16384,8,8194],[25610,4,1024,16384,2,8200],[25610,5,1024,16384,2,8200],[25612,0,1024,16384,8,8196],[25612,5,1024,16384,4,8200],[25614,0,1024,16384,8,8198],[25614,4,1024,16384,2,8204],[25614,5,1024,16384,6,8200],[25616,0,1024,16384,16,8192],[25616,1,1024,16384,16,8192],[25620,0,1024,16384,16,8196],[25620,1,1024,16384,16,8196],[25620,5,1024,16384,4,8208],[25624,0,1024,16384,24,8192],[25624,1,1024,16384,16,8200],[25628,0,1024,16384,24,8196],[25628,1,1024,16384,16,8204],[25628,5,1024,16384,4,8216],[25632,0,1024,16384,32,8192],[25632,1,1024,16384,32,8192],[25632,2,1024,16384,32,8192],[25640,0,1024,16384,40,8192],[25640,1,1024,16384,32,8200],[25640,2,1024,16384,32,8200],[25648,0,1024,16384,48,8192],[25648,1,1024,16384,48,8192],[25648,2,1024,16384,32,8208],[25656,0,1024,16384,56,8192],[25656,1,1024,16384,48,8200],[25656,2,1024,16384,32,8216],[26625,6,1,2048,8192,16384],[26625,7,1,2048,8192,16384],[26626,7,2,2048,8192,16384],[26627,7,3,2048,8192,16384],[26634,7,2,2048,8200,16384],[26634,9,2,2048,8,24576],[26636,9,4,2048,8,24576],[26638,9,6,2048,8,24576],[26641,6,1,2064,8192,16384],[26644,9,4,2048,16,24576],[26652,9,4,2048,24,24576],[26657,6,1,2080,8192,16384],[26657,7,1,2080,8192,16384],[26658,7,2,2080,8192,16384],[26659,7,3,2080,8192,16384],[26666,7,2,2080,8200,16384],[26673,6,1,2096,8192,16384],[26688,0,64,8192,2048,16384],[26704,0,64,8192,2064,16384],[26704,9,64,8192,16,18432],[26708,9,2112,8196,16,16384],[26720,0,64,8192,2080,16384],[26720,9,64,8192,32,18432],[26736,0,64,8192,2096,16384],[26736,9,64,8192,48,18432],[26752,0,128,8192,2048,16384],[26752,1,128,8192,2048,16384],[26760,1,128,8200,2048,16384],[26784,0,128,8192,2080,16384],[26784,1,128,8192,2080,16384],[26784,9,128,8192,32,18432],[26792,1,128,8200,2080,16384],[26816,0,192,8192,2048,16384],[26848,0,192,8192,2080,16384],[26848,9,192,8192,32,18432],[27137,6,1,2048,8192,16896],[27137,7,1,2048,8192,16896],[27138,3,2,2048,512,24576],[27138,7,2,2048,8192,16896],[27139,7,3,2048,8192,16896],[27140,3,4,2048,512,24576],[27140,4,4,2048,512,24576],[27142,3,6,2048,512,24576],[27144,1,8,512,2048,24576],[27144,2,8,512,2048,24576],[27152,2,16,512,2048,24576],[27152,6,16,512,8192,18432],[27153,6,513,2064,8192,16384],[27160,2,24,512,2048,24576],[27168,6,32,512,8192,18432],[27168,7,32,512,8192,18432],[27169,6,513,2080,8192,16384],[27169,7,513,2080,8192,16384],[27170,7,514,2080,8192,16384],[27171,7,515,2080,8192,16384],[27184,6,48,512,8192,18432],[27185,6,513,2096,8192,16384],[27200,0,64,8192,2048,16896],[27200,4,64,8192,512,18432],[27200,5,64,8192,512,18432],[27204,4,2112,8196,512,16384],[27264,0,128,8192,2048,16896],[27264,1,128,8192,2048,16896],[27264,5,128,8192,512,18432],[27272,1,640,8200,2048,16384],[27328,0,192,8192,2048,16896],[27328,5,192,8192,512,18432],[32779,13,1,8,32768,2],[32779,14,1,8,32768,2],[32781,13,1,8,32768,4],[32781,14,1,8,32768,4],[32783,13,1,8,32768,6],[32783,14,1,8,32768,6],[32789,6,1,16,4,32768],[32789,13,1,16,32768,4],[32789,14,1,16,32768,4],[32790,13,2,16,32768,4],[32790,14,2,16,32768,4],[32791,13,3,16,32768,4],[32791,14,3,16,32768,4],[32794,13,2,16,32768,8],[32794,14,2,16,32768,8],[32797,13,1,24,32768,4],[32797,14,1,24,32768,4],[32798,13,2,16,32768,12],[32798,14,2,16,32768,12],[32799,13,3,24,32768,4],[32799,14,3,24,32768,4],[32810,7,2,32,8,32768],[32810,13,2,32,32768,8],[32810,14,2,32,32768,8],[32812,13,4,32,32768,8],[32812,14,4,32,32768,8],[32814,13,6,32,32768,8],[32814,14,6,32,32768,8],[32820,13,4,32,32768,16],[32820,14,4,32,32768,16],[32826,13,2,48,32768,8],[32826,14,2,48,32768,8],[32828,13,4,32,32768,24],[32828,14,4,32,32768,24],[32830,13,6,48,32768,8],[32830,14,6,48,32768,8],[32835,9,2,64,32768,1],[32835,14,2,64,32768,1],[32837,4,4,64,1,32768],[32837,9,4,64,32768,1],[32837,14,4,64,32768,1],[32839,9,6,64,32768,1],[32839,14,6,64,32768,1],[32849,2,1,16,64,32768],[32849,10,1,16,64,32768],[32849,14,1,16,32768,64],[32852,0,4,64,16,32768],[32852,12,4,64,16,32768],[32852,14,4,64,32768,16],[32856,11,8,64,32768,16],[32856,14,8,64,32768,16],[32860,14,12,64,32768,16],[32865,10,1,32,64,32768],[32865,14,1,32,32768,64],[32872,11,8,64,32768,32],[32872,14,8,64,32768,32],[32881,10,1,48,64,32768],[32881,14,1,48,32768,64],[32884,14,4,96,32768,16],[32888,11,8,64,32768,48],[32888,14,8,64,32768,48],[32892,14,12,96,32768,16],[32901,9,4,128,32768,1],[32901,14,4,128,32768,1],[32902,9,4,128,32768,2],[32902,14,4,128,32768,2],[32903,9,4,128,32768,3],[32903,14,4,128,32768,3],[32906,5,8,128,2,32768],[32906,8,8,128,2,32768],[32906,14,8,128,32768,2],[32907,14,8,129,32768,2],[32910,14,12,128,32768,2],[32911,14,12,129,32768,2],[32929,10,1,32,128,32768],[32929,14,1,32,32768,128],[32930,3,2,32,128,32768],[32930,10,2,32,128,32768],[32930,14,2,32,32768,128],[32931,10,3,32,128,32768],[32931,14,3,32,32768,128],[32936,1,8,128,32,32768],[32936,11,8,128,32768,32],[32936,14,8,128,32768,32],[32944,11,16,128,32768,32],[32944,14,16,128,32768,32],[32952,11,24,128,32768,32],[32952,14,24,128,32768,32],[32962,9,2,64,32768,128],[32962,14,2,64,32768,128],[32963,9,2,64,32768,129],[32963,14,2,64,32768,129],[32965,9,4,192,32768,1],[32965,14,4,192,32768,1],[32967,9,6,192,32768,1],[32967,14,6,192,32768,1],[32976,11,16,128,32768,64],[32976,14,16,128,32768,64],[32977,14,16,129,32768,64],[32993,10,1,32,192,32768],[32993,14,1,32,32768,192],[32994,14,2,96,32768,128],[32995,14,3,96,32768,128],[33000,11,8,192,32768,32],[33000,14,8,192,32768,32],[33008,11,16,128,32768,96],[33008,14,16,128,32768,96],[33009,14,48,129,32768,64],[33016,11,24,192,32768,32],[33016,14,24,192,32768,32],[33034,7,2,256,8,32768],[33034,12,2,256,8,32768],[33036,12,4,256,8,32768],[33038,12,6,256,8,32768],[33044,12,4,256,16,32768],[33052,12,4,256,24,32768],[33066,7,2,288,8,32768],[33089,10,1,256,64,32768],[33096,11,8,64,32768,256],[33105,10,1,272,64,32768],[33108,12,4,320,16,32768],[33112,11,8,64,32768,272],[33112,14,8,64,33024,16],[33121,10,1,288,64,32768],[33128,11,8,64,32768,288],[33128,14,8,64,33024,32],[33137,10,1,304,64,32768],[33144,11,8,64,32768,304],[33144,14,8,64,33024,48],[33153,10,1,256,128,32768],[33154,3,2,256,128,32768],[33154,10,2,256,128,32768],[33155,10,3,256,128,32768],[33160,1,8,128,256,32768],[33160,11,8,128,32768,256],[33168,11,16,128,32768,256],[33176,11,24,128,32768,256],[33185,10,1,288,128,32768],[33186,3,2,288,128,32768],[33186,10,2,288,128,32768],[33187,10,3,288,128,32768],[33192,1,8,128,288,32768],[33192,11,8,128,32768,288],[33192,14,8,128,33024,32],[33200,11,16,128,32768,288],[33200,14,16,128,33024,32],[33208,11,24,128,32768,288],[33208,14,24,128,33024,32],[33217,10,1,256,192,32768],[33224,11,8,192,32768,256],[33232,11,16,128,32768,320],[33232,14,16,128,33024,64],[33240,11,24,192,32768,256],[33249,10,1,288,192,32768],[33256,11,8,192,32768,288],[33256,14,8,192,33024,32],[33264,11,16,128,32768,352],[33264,14,16,128,33024,96],[33272,11,24,192,32768,288],[33272,14,24,192,33024,32],[33283,6,512,32768,2,1],[33285,6,512,32768,4,1],[33285,7,512,32768,4,1],[33286,7,512,32768,4,2],[33287,6,512,32768,6,1],[33287,7,512,32768,4,3],[33345,1,512,32768,64,1],[33345,2,512,32768,64,1],[33409,2,512,32768,128,1],[33410,2,512,32768,128,2],[33410,6,512,32768,2,128],[33411,2,512,32768,128,3],[33411,6,512,32768,2,129],[33472,1,512,32768,64,128],[33473,1,512,32768,64,129],[33473,2,512,32768,192,1],[33801,13,1,8,32768,1024],[33803,13,1,8,32768,1026],[33803,14,1,8,33792,2],[33805,13,1,8,32768,1028],[33805,14,1,8,33792,4],[33807,13,1,8,32768,1030],[33807,14,1,8,33792,6],[33809,6,1,16,1024,32768],[33809,13,1,16,32768,1024],[33810,13,2,16,32768,1024],[33811,13,3,16,32768,1024],[33813,6,1,16,1028,32768],[33813,13,1,16,32768,1028],[33813,14,1,16,33792,4],[33814,13,2,16,32768,1028],[33814,14,2,16,33792,4],[33815,13,3,16,32768,1028],[33815,14,3,16,33792,4],[33817,13,1,24,32768,1024],[33818,13,2,16,32768,1032],[33818,14,2,16,33792,8],[33819,13,3,24,32768,1024],[33821,13,1,24,32768,1028],[33821,14,1,24,33792,4],[33822,13,2,16,32768,1036],[33822,14,2,16,33792,12],[33823,13,3,24,32768,1028],[33823,14,3,24,33792,4],[33825,6,1,32,1024,32768],[33825,7,1,32,1024,32768],[33825,13,1,32,32768,1024],[33826,7,2,32,1024,32768],[33826,13,2,32,32768,1024],[33827,7,3,32,1024,32768],[33827,13,3,32,32768,1024],[33828,13,4,32,32768,1024],[33829,13,5,32,32768,1024],[33830,13,6,32,32768,1024],[33831,13,7,32,32768,1024],[33833,13,1,40,32768,1024],[33834,7,2,32,1032,32768],[33834,13,2,32,32768,1032],[33834,14,2,32,33792,8],[33835,13,3,40,32768,1024],[33836,13,4,32,32768,1032],[33836,14,4,32,33792,8],[33837,13,5,40,32768,1024],[33838,13,6,32,32768,1032],[33838,14,6,32,33792,8],[33839,13,7,40,32768,1024],[33841,6,1,48,1024,32768],[33841,13,1,48,32768,1024],[33842,13,2,48,32768,1024],[33843,13,3,48,32768,1024],[33844,13,4,32,32768,1040],[33844,14,4,32,33792,16],[33845,13,5,48,32768,1024],[33846,13,6,48,32768,1024],[33847,13,7,48,32768,1024],[33849,13,1,56,32768,1024],[33850,13,2,48,32768,1032],[33850,14,2,48,33792,8],[33851,13,3,56,32768,1024],[33852,13,4,32,32768,1048],[33852,14,4,32,33792,24],[33853,13,5,56,32768,1024],[33854,13,6,48,32768,1032],[33854,14,6,48,33792,8],[33855,13,7,56,32768,1024],[33857,4,64,1024,1,32768],[33857,5,64,1024,1,32768],[33857,8,64,1024,1,32768],[33861,4,64,1028,1,32768],[33872,0,64,1024,16,32768],[33872,12,64,1024,16,32768],[33876,0,64,1028,16,32768],[33876,12,64,1028,16,32768],[33888,0,64,1024,32,32768],[33888,12,64,1024,32,32768],[33904,0,64,1024,48,32768],[33904,12,64,1024,48,32768],[33921,5,128,1024,1,32768],[33921,8,128,1024,1,32768],[33922,5,128,1024,2,32768],[33922,8,128,1024,2,32768],[33923,5,128,1024,3,32768],[33923,8,128,1024,3,32768],[33930,5,128,1032,2,32768],[33930,8,128,1032,2,32768],[33952,0,128,1024,32,32768],[33952,1,128,1024,32,32768],[33952,12,128,1024,32,32768],[33960,1,128,1032,32,32768],[33985,5,192,1024,1,32768],[33985,8,192,1024,1,32768],[34016,0,192,1024,32,32768],[34016,12,192,1024,32,32768],[34049,6,1,256,1024,32768],[34049,7,1,256,1024,32768],[34050,7,2,256,1024,32768],[34051,7,3,256,1024,32768],[34058,7,2,256,1032,32768],[34058,12,2,256,8,33792],[34060,12,4,256,8,33792],[34062,12,6,256,8,33792],[34065,6,1,272,1024,32768],[34068,12,4,256,16,33792],[34076,12,4,256,24,33792],[34081,6,1,288,1024,32768],[34081,7,1,288,1024,32768],[34082,7,2,288,1024,32768],[34083,7,3,288,1024,32768],[34090,7,2,288,1032,32768],[34097,6,1,304,1024,32768],[34112,0,64,1024,256,32768],[34128,0,64,1024,272,32768],[34128,12,64,1024,16,33024],[34132,12,320,1028,16,32768],[34144,0,64,1024,288,32768],[34144,12,64,1024,32,33024],[34160,0,64,1024,304,32768],[34160,12,64,1024,48,33024],[34176,0,128,1024,256,32768],[34176,1,128,1024,256,32768],[34184,1,128,1032,256,32768],[34208,0,128,1024,288,32768],[34208,1,128,1024,288,32768],[34208,12,128,1024,32,33024],[34216,1,128,1032,288,32768],[34240,0,192,1024,256,32768],[34272,0,192,1024,288,32768],[34272,12,192,1024,32,33024],[34840,6,2048,32768,8,16],[34856,6,2048,32768,8,32],[34856,7,2048,32768,8,32],[34864,7,2048,32768,16,32],[34872,6,2048,32768,8,48],[34872,7,2048,32768,24,32],[34896,3,2048,32768,64,16],[34896,7,2048,32768,16,64],[34912,3,2048,32768,64,32],[34928,3,2048,32768,64,48],[34928,7,2048,32768,16,96],[34976,3,2048,32768,128,32],[34976,4,2048,32768,128,32],[35008,4,2048,32768,128,64],[35040,3,2048,32768,192,32],[35040,4,2048,32768,128,96],[35080,6,2048,32768,8,256],[35080,7,2048,32768,8,256],[35088,7,2048,32768,16,256],[35096,6,2048,32768,8,272],[35096,7,2048,32768,24,256],[35112,6,2048,32768,8,288],[35112,7,2048,32768,8,288],[35120,7,2048,32768,16,288],[35128,6,2048,32768,8,304],[35128,7,2048,32768,24,288],[35136,3,2048,32768,64,256],[35152,3,2048,32768,64,272],[35152,7,2048,32768,16,320],[35168,3,2048,32768,64,288],[35184,3,2048,32768,64,304],[35184,7,2048,32768,16,352],[35200,3,2048,32768,128,256],[35200,4,2048,32768,128,256],[35232,3,2048,32768,128,288],[35232,4,2048,32768,128,288],[35264,3,2048,32768,192,256],[35264,4,2048,32768,128,320],[35296,3,2048,32768,192,288],[35296,4,2048,32768,128,352],[36874,8,8,4096,2,32768],[36876,8,8,4096,4,32768],[36878,8,8,4096,6,32768],[36884,6,16,4096,4,32768],[36884,8,16,4096,4,32768],[36885,6,16,4097,4,32768],[36892,8,24,4096,4,32768],[36930,9,2,64,32768,4096],[36931,9,2,64,32768,4097],[36931,14,2,64,36864,1],[36932,4,4,64,4096,32768],[36932,9,4,64,32768,4096],[36933,4,4,64,4097,32768],[36933,9,4,64,32768,4097],[36933,14,4,64,36864,1],[36934,9,6,64,32768,4096],[36935,9,6,64,32768,4097],[36935,14,6,64,36864,1],[36944,2,16,4096,64,32768],[36944,10,16,4096,64,32768],[36945,2,16,4097,64,32768],[36945,10,16,4097,64,32768],[36960,10,32,4096,64,32768],[36961,10,32,4097,64,32768],[36976,10,48,4096,64,32768],[36977,10,48,4097,64,32768],[36996,9,4,128,32768,4096],[36997,9,4,128,32768,4097],[36997,14,4,128,36864,1],[36998,9,4,128,32768,4098],[36998,14,4,128,36864,2],[36999,9,4,128,32768,4099],[36999,14,4,128,36864,3],[37002,8,8,4224,2,32768],[37024,10,32,4096,128,32768],[37025,10,32,4097,128,32768],[37026,10,32,4098,128,32768],[37027,10,32,4099,128,32768],[37058,9,2,64,32768,4224],[37058,14,2,64,36864,128],[37059,9,2,64,32768,4225],[37059,14,2,64,36864,129],[37060,9,4,192,32768,4096],[37061,9,4,192,32768,4097],[37061,14,4,192,36864,1],[37062,9,6,192,32768,4096],[37063,9,6,192,32768,4097],[37063,14,6,192,36864,1],[37088,10,32,4096,192,32768],[37089,10,32,4097,192,32768],[37122,3,2,256,4096,32768],[37124,3,4,256,4096,32768],[37124,4,4,256,4096,32768],[37126,3,6,256,4096,32768],[37128,1,8,4096,256,32768],[37128,2,8,4096,256,32768],[37136,2,16,4096,256,32768],[37144,2,24,4096,256,32768],[37185,10,1,256,64,36864],[37188,4,4,320,4096,32768],[37200,2,16,4096,320,32768],[37200,10,16,4096,64,33024],[37201,10,272,4097,64,32768],[37216,10,32,4096,64,33024],[37217,10,288,4097,64,32768],[37232,10,48,4096,64,33024],[37233,10,304,4097,64,32768],[37249,10,1,256,128,36864],[37250,3,2,256,4224,32768],[37250,10,2,256,128,36864],[37251,10,3,256,128,36864],[37256,1,8,4224,256,32768],[37280,10,32,4096,128,33024],[37281,10,288,4097,128,32768],[37282,10,288,4098,128,32768],[37283,10,288,4099,128,32768],[37313,10,1,256,192,36864],[37344,10,32,4096,192,33024],[37345,10,288,4097,192,32768],[37378,6,512,32768,2,4096],[37379,6,512,32768,2,4097],[37380,6,512,32768,4,4096],[37380,7,512,32768,4,4096],[37381,6,512,32768,4,4097],[37381,7,512,32768,4,4097],[37382,6,512,32768,6,4096],[37382,7,512,32768,4,4098],[37383,6,512,32768,6,4097],[37383,7,512,32768,4,4099],[37440,1,512,32768,64,4096],[37440,2,512,32768,64,4096],[37441,1,512,32768,64,4097],[37441,2,512,32768,64,4097],[37504,2,512,32768,128,4096],[37505,2,512,32768,128,4097],[37506,2,512,32768,128,4098],[37506,6,512,32768,2,4224],[37507,2,512,32768,128,4099],[37507,6,512,32768,2,4225],[37568,1,512,32768,64,4224],[37568,2,512,32768,192,4096],[37569,1,512,32768,64,4225],[37569,2,512,32768,192,4097],[37898,8,8,4096,2,33792],[37900,8,8,4096,4,33792],[37902,8,8,4096,6,33792],[37904,6,16,4096,1024,32768],[37905,6,16,4097,1024,32768],[37908,6,16,4096,1028,32768],[37908,8,16,4096,4,33792],[37909,6,16,4097,1028,32768],[37916,8,24,4096,4,33792],[37920,6,32,4096,1024,32768],[37920,7,32,4096,1024,32768],[37921,6,32,4097,1024,32768],[37921,7,32,4097,1024,32768],[37922,7,32,4098,1024,32768],[37923,7,32,4099,1024,32768],[37936,6,48,4096,1024,32768],[37937,6,48,4097,1024,32768],[37952,4,64,1024,4096,32768],[37952,5,64,1024,4096,32768],[37953,4,64,1024,4097,32768],[37953,5,64,1024,4097,32768],[37953,8,64,1024,1,36864],[37956,4,64,1028,4096,32768],[37957,4,64,1028,4097,32768],[38016,5,128,1024,4096,32768],[38017,5,128,1024,4097,32768],[38017,8,128,1024,1,36864],[38018,5,128,1024,4098,32768],[38018,8,128,1024,2,36864],[38019,5,128,1024,4099,32768],[38019,8,128,1024,3,36864],[38026,8,1032,4224,2,32768],[38080,5,192,1024,4096,32768],[38081,5,192,1024,4097,32768],[38081,8,192,1024,1,36864],[38145,6,1,256,1024,36864],[38145,7,1,256,1024,36864],[38146,3,2,256,4096,33792],[38146,7,2,256,1024,36864],[38147,7,3,256,1024,36864],[38148,3,4,256,4096,33792],[38148,4,4,256,4096,33792],[38150,3,6,256,4096,33792],[38152,1,8,4096,256,33792],[38152,2,8,4096,256,33792],[38160,2,16,4096,256,33792],[38160,6,16,4096,1024,33024],[38161,6,272,4097,1024,32768],[38168,2,24,4096,256,33792],[38176,6,32,4096,1024,33024],[38176,7,32,4096,1024,33024],[38177,6,288,4097,1024,32768],[38177,7,288,4097,1024,32768],[38178,7,288,4098,1024,32768],[38179,7,288,4099,1024,32768],[38192,6,48,4096,1024,33024],[38193,6,304,4097,1024,32768],[38208,0,64,1024,256,36864],[38208,4,64,1024,4096,33024],[38208,5,64,1024,4096,33024],[38212,4,320,1028,4096,32768],[38272,0,128,1024,256,36864],[38272,1,128,1024,256,36864],[38272,5,128,1024,4096,33024],[38280,1,1032,4224,256,32768],[38336,0,192,1024,256,36864],[38336,5,192,1024,4096,33024],[40963,3,8192,32768,1,2],[40965,3,8192,32768,1,4],[40965,4,8192,32768,1,4],[40966,4,8192,32768,2,4],[40967,3,8192,32768,1,6],[40967,4,8192,32768,3,4],[40970,0,8192,32768,8,2],[40970,4,8192,32768,2,8],[40970,5,8192,32768,2,8],[40972,0,8192,32768,8,4],[40972,5,8192,32768,4,8],[40974,0,8192,32768,8,6],[40974,4,8192,32768,2,12],[40974,5,8192,32768,6,8],[40980,0,8192,32768,16,4],[40980,1,8192,32768,16,4],[40980,5,8192,32768,4,16],[40984,1,8192,32768,16,8],[40988,0,8192,32768,24,4],[40988,1,8192,32768,16,12],[40988,5,8192,32768,4,24],[41000,1,8192,32768,32,8],[41000,2,8192,32768,32,8],[41008,2,8192,32768,32,16],[41016,1,8192,32768,48,8],[41016,2,8192,32768,32,24],[41985,3,8192,32768,1,1024],[41985,4,8192,32768,1,1024],[41985,5,8192,32768,1,1024],[41986,4,8192,32768,2,1024],[41986,5,8192,32768,2,1024],[41987,3,8192,32768,1,1026],[41987,4,8192,32768,3,1024],[41987,5,8192,32768,3,1024],[41988,5,8192,32768,4,1024],[41989,3,8192,32768,1,1028],[41989,4,8192,32768,1,1028],[41989,5,8192,32768,5,1024],[41990,4,8192,32768,2,1028],[41990,5,8192,32768,6,1024],[41991,3,8192,32768,1,1030],[41991,4,8192,32768,3,1028],[41991,5,8192,32768,7,1024],[41992,0,8192,32768,8,1024],[41994,0,8192,32768,8,1026],[41994,4,8192,32768,2,1032],[41994,5,8192,32768,2,1032],[41996,0,8192,32768,8,1028],[41996,5,8192,32768,4,1032],[41998,0,8192,32768,8,1030],[41998,4,8192,32768,2,1036],[41998,5,8192,32768,6,1032],[42000,0,8192,32768,16,1024],[42000,1,8192,32768,16,1024],[42004,0,8192,32768,16,1028],[42004,1,8192,32768,16,1028],[42004,5,8192,32768,4,1040],[42008,0,8192,32768,24,1024],[42008,1,8192,32768,16,1032],[42012,0,8192,32768,24,1028],[42012,1,8192,32768,16,1036],[42012,5,8192,32768,4,1048],[42016,0,8192,32768,32,1024],[42016,1,8192,32768,32,1024],[42016,2,8192,32768,32,1024],[42024,0,8192,32768,40,1024],[42024,1,8192,32768,32,1032],[42024,2,8192,32768,32,1032],[42032,0,8192,32768,48,1024],[42032,1,8192,32768,48,1024],[42032,2,8192,32768,32,1040],[42040,0,8192,32768,56,1024],[42040,1,8192,32768,48,1032],[42040,2,8192,32768,32,1048],[49155,3,16384,32768,1,2],[49155,6,16384,32768,2,1],[49157,3,16384,32768,1,4],[49157,4,16384,32768,1,4],[49157,6,16384,32768,4,1],[49157,7,16384,32768,4,1],[49158,4,16384,32768,2,4],[49158,7,16384,32768,4,2],[49159,3,16384,32768,1,6],[49159,4,16384,32768,3,4],[49159,6,16384,32768,6,1],[49159,7,16384,32768,4,3],[49162,0,16384,32768,8,2],[49162,4,16384,32768,2,8],[49162,5,16384,32768,2,8],[49162,7,16384,32768,8,2],[49164,0,16384,32768,8,4],[49164,5,16384,32768,4,8],[49166,0,16384,32768,8,6],[49166,4,16384,32768,2,12],[49166,5,16384,32768,6,8],[49166,7,16384,32768,12,2],[49172,0,16384,32768,16,4],[49172,1,16384,32768,16,4],[49172,5,16384,32768,4,16],[49172,6,16384,32768,4,16],[49176,1,16384,32768,16,8],[49176,6,16384,32768,8,16],[49180,0,16384,32768,24,4],[49180,1,16384,32768,16,12],[49180,5,16384,32768,4,24],[49180,6,16384,32768,12,16],[49192,1,16384,32768,32,8],[49192,2,16384,32768,32,8],[49192,6,16384,32768,8,32],[49192,7,16384,32768,8,32],[49200,2,16384,32768,32,16],[49200,7,16384,32768,16,32],[49208,1,16384,32768,48,8],[49208,2,16384,32768,32,24],[49208,6,16384,32768,8,48],[49208,7,16384,32768,24,32],[49217,1,16384,32768,64,1],[49217,2,16384,32768,64,1],[49217,4,16384,32768,1,64],[49217,5,16384,32768,1,64],[49232,0,16384,32768,16,64],[49232,2,16384,32768,64,16],[49232,3,16384,32768,64,16],[49232,7,16384,32768,16,64],[49248,0,16384,32768,32,64],[49248,3,16384,32768,64,32],[49264,0,16384,32768,48,64],[49264,2,16384,32768,96,16],[49264,3,16384,32768,64,48],[49264,7,16384,32768,16,96],[49281,2,16384,32768,128,1],[49281,5,16384,32768,1,128],[49282,2,16384,32768,128,2],[49282,3,16384,32768,128,2],[49282,5,16384,32768,2,128],[49282,6,16384,32768,2,128],[49283,2,16384,32768,128,3],[49283,3,16384,32768,129,2],[49283,5,16384,32768,3,128],[49283,6,16384,32768,2,129],[49312,0,16384,32768,32,128],[49312,1,16384,32768,32,128],[49312,3,16384,32768,128,32],[49312,4,16384,32768,128,32],[49344,1,16384,32768,64,128],[49344,4,16384,32768,128,64],[49345,1,16384,32768,64,129],[49345,2,16384,32768,192,1],[49345,4,16384,32768,129,64],[49345,5,16384,32768,1,192],[49376,0,16384,32768,32,192],[49376,1,16384,32768,96,128],[49376,3,16384,32768,192,32],[49376,4,16384,32768,128,96],[49432,6,16384,33024,8,16],[49448,6,16384,33024,8,32],[49448,7,16384,33024,8,32],[49456,7,16384,33024,16,32],[49464,6,16384,33024,8,48],[49464,7,16384,33024,24,32],[49488,3,16384,33024,64,16],[49488,7,16384,33024,16,64],[49504,3,16384,33024,64,32],[49520,3,16384,33024,64,48],[49520,7,16384,33024,16,96],[49568,3,16384,33024,128,32],[49568,4,16384,33024,128,32],[49600,4,16384,33024,128,64],[49632,3,16384,33024,192,32],[49632,4,16384,33024,128,96],[49667,6,16896,32768,2,1],[49669,6,16896,32768,4,1],[49669,7,16896,32768,4,1],[49670,7,16896,32768,4,2],[49671,6,16896,32768,6,1],[49671,7,16896,32768,4,3],[49729,1,16896,32768,64,1],[49729,2,16896,32768,64,1],[49793,2,16896,32768,128,1],[49794,2,16896,32768,128,2],[49794,6,16896,32768,2,128],[49795,2,16896,32768,128,3],[49795,6,16896,32768,2,129],[49856,1,16896,32768,64,128],[49857,1,16896,32768,64,129],[49857,2,16896,32768,192,1],[50179,3,16384,33792,1,2],[50181,3,16384,33792,1,4],[50181,4,16384,33792,1,4],[50182,4,16384,33792,2,4],[50183,3,16384,33792,1,6],[50183,4,16384,33792,3,4],[50186,0,16384,33792,8,2],[50186,4,16384,33792,2,8],[50186,5,16384,33792,2,8],[50188,0,16384,33792,8,4],[50188,5,16384,33792,4,8],[50190,0,16384,33792,8,6],[50190,4,16384,33792,2,12],[50190,5,16384,33792,6,8],[50196,0,16384,33792,16,4],[50196,1,16384,33792,16,4],[50196,5,16384,33792,4,16],[50200,1,16384,33792,16,8],[50204,0,16384,33792,24,4],[50204,1,16384,33792,16,12],[50204,5,16384,33792,4,24],[50216,1,16384,33792,32,8],[50216,2,16384,33792,32,8],[50224,2,16384,33792,32,16],[50232,1,16384,33792,48,8],[50232,2,16384,33792,32,24],[51224,6,18432,32768,8,16],[51240,6,18432,32768,8,32],[51240,7,18432,32768,8,32],[51248,7,18432,32768,16,32],[51256,6,18432,32768,8,48],[51256,7,18432,32768,24,32],[51280,3,18432,32768,64,16],[51280,7,18432,32768,16,64],[51296,3,18432,32768,64,32],[51312,3,18432,32768,64,48],[51312,7,18432,32768,16,96],[51360,3,18432,32768,128,32],[51360,4,18432,32768,128,32],[51392,4,18432,32768,128,64],[51424,3,18432,32768,192,32],[51424,4,18432,32768,128,96],[51480,6,18432,33024,8,16],[51496,6,18432,33024,8,32],[51496,7,18432,33024,8,32],[51504,7,18432,33024,16,32],[51512,6,18432,33024,8,48],[51512,7,18432,33024,24,32],[51536,3,18432,33024,64,16],[51536,7,18432,33024,16,64],[51552,3,18432,33024,64,32],[51568,3,18432,33024,64,48],[51568,7,18432,33024,16,96],[51616,3,18432,33024,128,32],[51616,4,18432,33024,128,32],[51648,4,18432,33024,128,64],[51680,3,18432,33024,192,32],[51680,4,18432,33024,128,96],[53251,6,16384,36864,2,1],[53253,6,16384,36864,4,1],[53253,7,16384,36864,4,1],[53254,7,16384,36864,4,2],[53255,6,16384,36864,6,1],[53255,7,16384,36864,4,3],[53313,1,16384,36864,64,1],[53313,2,16384,36864,64,1],[53377,2,16384,36864,128,1],[53378,2,16384,36864,128,2],[53378,6,16384,36864,2,128],[53379,2,16384,36864,128,3],[53379,6,16384,36864,2,129],[53440,1,16384,36864,64,128],[53441,1,16384,36864,64,129],[53441,2,16384,36864,192,1],[53763,6,16896,36864,2,1],[53765,6,16896,36864,4,1],[53765,7,16896,36864,4,1],[53766,7,16896,36864,4,2],[53767,6,16896,36864,6,1],[53767,7,16896,36864,4,3],[53825,1,16896,36864,64,1],[53825,2,16896,36864,64,1],[53889,2,16896,36864,128,1],[53890,2,16896,36864,128,2],[53890,6,16896,36864,2,128],[53891,2,16896,36864,128,3],[53891,6,16896,36864,2,129],[53952,1,16896,36864,64,128],[53953,1,16896,36864,64,129],[53953,2,16896,36864,192,1],[57347,3,24576,32768,1,2],[57349,3,24576,32768,1,4],[57349,4,24576,32768,1,4],[57350,4,24576,32768,2,4],[57351,3,24576,32768,1,6],[57351,4,24576,32768,3,4],[57354,0,24576,32768,8,2],[57354,4,24576,32768,2,8],[57354,5,24576,32768,2,8],[57356,0,24576,32768,8,4],[57356,5,24576,32768,4,8],[57358,0,24576,32768,8,6],[57358,4,24576,32768,2,12],[57358,5,24576,32768,6,8],[57364,0,24576,32768,16,4],[57364,1,24576,32768,16,4],[57364,5,24576,32768,4,16],[57368,1,24576,32768,16,8],[57372,0,24576,32768,24,4],[57372,1,24576,32768,16,12],[57372,5,24576,32768,4,24],[57384,1,24576,32768,32,8],[57384,2,24576,32768,32,8],[57392,2,24576,32768,32,16],[57400,1,24576,32768,48,8],[57400,2,24576,32768,32,24],[58371,3,24576,33792,1,2],[58373,3,24576,33792,1,4],[58373,4,24576,33792,1,4],[58374,4,24576,33792,2,4],[58375,3,24576,33792,1,6],[58375,4,24576,33792,3,4],[58378,0,24576,33792,8,2],[58378,4,24576,33792,2,8],[58378,5,24576,33792,2,8],[58380,0,24576,33792,8,4],[58380,5,24576,33792,4,8],[58382,0,24576,33792,8,6],[58382,4,24576,33792,2,12],[58382,5,24576,33792,6,8],[58388,0,24576,33792,16,4],[58388,1,24576,33792,16,4],[58388,5,24576,33792,4,16],[58392,1,24576,33792,16,8],[58396,0,24576,33792,24,4],[58396,1,24576,33792,16,12],[58396,5,24576,33792,4,24],[58408,1,24576,33792,32,8],[58408,2,24576,33792,32,8],[58416,2,24576,33792,32,16],[58424,1,24576,33792,48,8],[58424,2,24576,33792,32,24]]
w=list(map(F,["0","687525/1475275207","3455750353639/18440940087500","218687163861/9220470043750","825030/1475275207","1491775807/14752752070","3433405791139/18440940087500","825030/1475275207","0","304627788861/18440940087500","825030/1475275207","1549779094889/18440940087500","2031842547611/18440940087500","3457469166139/18440940087500","137505/1475275207","1491775807/14752752070"]))
a=original_audit({"events":[{"iteration":0,"exact_replay":{"weights":list(map(str,w))}}]})
print("GAP_AUDIT="+json.dumps(a),flush=True)

mass=lambda S:sum(w[i] for i in vs(S))
disk32=[];pairnorm=[];clipped=[]
for k,(I,j,A,B,C,D) in enumerate(MOTIFS):
 if not mass(I)<=F(1,2)<=mass(I)+w[j]:continue
 aa,bb,cc,dd=map(mass,[A,B,C,D]);u=aa+bb;v=F(1,2)-aa-bb-dd
 if u*u+v*v<=F(2,25):pairnorm.append([k,str(u*u+v*v)])
 if all(a*u+b*v<=c for a,b,c in polygon(32)["facets"]):disk32.append(k)
print("GAP_DISKS="+json.dumps({"pairnorm":pairnorm[:10],"pairnorm_count":len(pairnorm),"disk32":disk32[:10],"disk32_count":len(disk32)}),flush=True)
print("GAP_PROFILE="+json.dumps(coordinate_profile(w)),flush=True)
