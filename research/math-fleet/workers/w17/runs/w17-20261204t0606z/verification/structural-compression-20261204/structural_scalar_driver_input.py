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
 assert str(F(best[0],D*D))==e['exact_replay']['ordinary_best']['cost']
 old=[];newonly=[];prod=[]
 for A in ind:
  T=ALL^(A|nb(A))
  if 2*(mass[A]+mass[T])>=D:
   row=[A,T,str(F(mass[A],D)),str(F(mass[A]+mass[T],D))]
   if 50*mass[A]>=11*D:old.append(row)
   elif 25000*mass[A]>=5429*D:newonly.append(row)
  if 100*mass[A]*mass[T]-10*D*mass[T]>=4*D*D:prod.append([A,T,str(F(mass[A],D)),str(F(mass[T],D))])
 collar=sorted([(D-mass[S],S) for S in SUPPORTS]);assert collar[0][0]*50>D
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



CASE_DATA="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"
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

def run():
 global MOTIFS
 import numpy as np
 from scipy.optimize import milp,linprog,Bounds,LinearConstraint
 from scipy.sparse import coo_matrix
 from scipy.linalg import qr
 from sympy import Matrix,Rational
 MOTIFS=sorted({(I,j,min(A,B),max(A,B),C,D) for I,j,A,B,C,D in enumerate_motifs()})
 inp=json.loads(gzip.decompress(base64.b64decode(CASE_DATA)));manifest=inp['live_assertions'];exprs=[];updated=0
 for r in manifest:
  ast=parse(r['assertion']);assert ast[0]=='assert';e=ast[1]
  if r['name'].startswith('base_') and e[0]=='or' and len(e)==3:
   z=e[1]
   if z[0]=='<' and isinstance(z[1],list) and z[1][:2]==['*','50'] and z[2]=='11':
    z[1][1]='25000';z[2]='5429';updated+=1
  r['assertion']=emit(['assert',e]);exprs.append(e)
 assert updated==412
 units=[];eq=[];gs=[]
 for name,e in zip([r['name'] for r in manifest],exprs):
  for cl in clauses(e):
   rs=[row(x) for x in cl]
   if len(rs)==1:
    v,b,is_eq=rs[0];(eq if is_eq else units).append((v,b))
   else:
    assert not any(t[2] for t in rs);gs.append([(v,b) for v,b,_ in rs])
 nbin=sum(map(len,gs));n=17+nbin;ri=[];ci=[];vv=[];lo=[];hi=[]
 def add(v,b,equality=False):
  k=len(lo)
  for i,x in v.items():
   if x:ri.append(k);ci.append(i);vv.append(float(x))
  lo.append(float(b) if equality else -np.inf);hi.append(float(b))
 for v,b in units:add({i:x for i,x in enumerate(v)},b)
 for v,b in eq:add({i:x for i,x in enumerate(v)},b,True)
 UP=[F(1,5)]*16+[F(1,20)]
 at=17;selectors=[]
 for g in gs:
  ids=[]
  for v,b in g:
   big=F(1,1000)+max(F(0),sum(max(F(0),x)*u for x,u in zip(v,UP))-b)
   dd={i:x for i,x in enumerate(v) if x};dd[at]=big;add(dd,b+big);ids.append(at);at+=1
  add({i:F(-1) for i in ids},F(-1));selectors.append(ids)
 A=coo_matrix((vv,(ri,ci)),shape=(len(lo),n)).tocsc();obj=np.zeros(n);obj[16]=-1
 print('MILP_CASE='+json.dumps({'maximum_independent_mask':37895,'continuous_variables':17,'binary_variables':nbin,'rows':len(lo),'updated_Mantel_guards':updated,'Mantel_threshold':'5429/25000','C5_threshold':'1/40'}),flush=True)
 t=time.monotonic();p=milp(obj,integrality=np.r_[np.zeros(17),np.ones(nbin)],bounds=Bounds(np.zeros(n),np.r_[np.array(UP,float),np.ones(nbin)]),constraints=LinearConstraint(A,np.array(lo),np.array(hi)),options={'time_limit':30,'mip_rel_gap':.01})
 proposal={'status':int(p.status),'message':p.message,'seconds':round(time.monotonic()-t,3),'margin':None if p.x is None else float(p.x[16]),'mip_nodes':getattr(p,'mip_node_count',None)}
 receipt={'target_verified':False,'scope':'MILP is a numerical model proposer only. No numerical infeasibility or zero margin is treated as a proof. Any accepted rational model must satisfy every original named logical assertion exactly, including the strengthened helpers.','case_maximum_independent_set':37895,'C5_threshold':'1/40','C5_kernel_run':47414662447,'Mantel_threshold':'5429/25000','Mantel_kernel_run':47415627047,'input_case_receipt_blob':'4ffcc677a537000a18cdee72cf1208f9278a49e1','assertions_sha256':sha(json.dumps(manifest,separators=(',',':')).encode()),'proposal':proposal,'terminal':'proposal_unresolved','updated_assertions':manifest}
 if p.x is not None and p.x[16]>1e-9 and all(abs(z-round(z))<1e-6 for z in p.x[17:]):
  choices=[next(k for k,i in enumerate(ids) if p.x[i]>.5) for ids in selectors]
  selected=units+[g[k] for g,k in zip(gs,choices)];II=[v for v,b in selected];BB=[b for v,b in selected];EE=[v for v,b in eq];EB=[b for v,b in eq]
  lp=linprog([0]*16+[-1],A_ub=np.array(II,float),b_ub=np.array(BB,float),A_eq=np.array(EE,float),b_eq=np.array(EB,float),bounds=[(0,float(u)) for u in UP],method='highs',options={'time_limit':5})
  receipt['lp_status']=int(lp.status)
  if lp.success and lp.x[16]>1e-9:
   def valid(x):
    return x[16]>0 and all(F(0)<=v<=u for v,u in zip(x,UP)) and all(sum(a*b for a,b in zip(v,x))==bb for v,bb in eq) and all(sum(a*b for a,b in zip(v,x))<=bb for v,bb in selected)
   x=None
   for den in [1000000,1000000000]:
    xx=[F(float(z)).limit_denominator(den) for z in lp.x]
    if valid(xx):x=xx;break
   if x is None:
    nz=np.flatnonzero(lp.x>1e-8);acts=EE[:];rhs=EB[:]
    for v,b in selected:
     if abs(float(b)-np.dot(np.array(v,float),lp.x))<1e-8:acts.append(v);rhs.append(b)
    for i,u in enumerate(UP):
     if abs(lp.x[i]-float(u))<1e-8:acts.append([F(int(j==i)) for j in range(17)]);rhs.append(u)
    ar=np.array(acts,float)[:,nz];_,r,piv=qr(ar.T,mode='economic',pivoting=True);ids=piv[:len(nz)]
    if np.linalg.matrix_rank(ar[ids])==len(nz):
     mat=Matrix([[Rational(acts[k][i].numerator,acts[k][i].denominator) for i in nz] for k in ids]);vec=Matrix([Rational(rhs[k].numerator,rhs[k].denominator) for k in ids]);sol=mat.inv(method='DM')*vec;xx=[F(0)]*17
     for i,z in zip(nz,sol):xx[i]=F(int(z.p),int(z.q))
     if valid(xx):x=xx
   if x is not None:
    w=x[:16];assert all(check(e,w) for e in exprs)
    lin=minimal_audit(w);m=lambda S:sum(w[i] for i in vs(S))
    assert all(m(A)<F(5429,25000) or m(A)+m(ALL^(A|nbr(A)))<F(1,2) for A in range(1,65536) if not(A&nbr(A)))
    assert all(m(ALL^S)>F(1,40) for S in SUPPORTS)
    receipt['terminal']='exact_rational_model';receipt['selected_literals']=choices;receipt['margin']=str(x[16]);receipt['exact_linear_replay']=lin
    print('EXACT_MODEL='+json.dumps({'weights':list(map(str,w)),'margin':str(x[16]),'ordinary_best':lin['ordinary_best']}),flush=True)
    receipt['original_and_helper_audit']=original_audit({'events':[{'iteration':0,'exact_replay':lin}]})
    receipt['coordinate_profile']=coordinate_profile(w)
    print('COORDINATE_PROFILE='+json.dumps({k:v for k,v in receipt['coordinate_profile'].items() if k not in ['trials','coordinate_margins']}),flush=True)
    proper=[879,891,951,957,1005,3286,6255,6267,6327,6333,6381,8662,29497,31015,36647,40505,52999,56888,62264,63751]
    receipt['exploratory_proper_C5_3_100']=[[S,str(m(ALL^S))] for S in proper if m(ALL^S)<=F(3,100)]
 print('MILP_RESULT='+json.dumps({'terminal':receipt['terminal'],'proposal':proposal,'margin':receipt.get('margin'),'ordinary_best':receipt.get('exact_linear_replay',{}).get('ordinary_best')}),flush=True)
 raw=json.dumps(receipt,indent=2)+'\n';gz=gzip.compress(raw.encode(),mtime=0);b64=base64.b64encode(gz).decode();chunks=[b64[i:i+8000] for i in range(0,len(b64),8000)]
 header={'raw_bytes':len(raw.encode()),'raw_sha256':sha(raw.encode()),'gzip_bytes':len(gz),'gzip_sha256':sha(gz),'chunks':len(chunks),'summary':{'terminal':receipt['terminal'],'proposal':proposal}}
 print('MILP_HEADER='+json.dumps(header),flush=True)
 while True:
  cmd=input()
  if cmd=='quit':break
  if cmd=='header':print('MILP_HEADER='+json.dumps(header),flush=True)
  elif cmd.startswith('get '):
   i=int(cmd[4:]);print('MILP_CHUNK='+json.dumps({'index':i,'data':chunks[i]}),flush=True)
  else:print('MILP_ERROR=use header, get INDEX, or quit',flush=True)
 print('MILP_DONE',flush=True)
if __name__=='__main__':
 settings=termios.tcgetattr(0);settings[3]&=~(termios.ECHO|termios.ICANON);termios.tcsetattr(0,termios.TCSANOW,settings)
 run()
