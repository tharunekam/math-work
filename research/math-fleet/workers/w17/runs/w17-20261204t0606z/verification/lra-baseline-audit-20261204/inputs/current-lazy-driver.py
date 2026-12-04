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

def run():
 motifs=sorted({(I,j,min(A,B),max(A,B),C,D) for I,j,A,B,C,D in enumerate_motifs()})
 polys={8:polygon(8),32:polygon(32)};inds=[s for s in range(1,65536) if not(s&nbr(s))]
 sm=lambda S:plus([f'w{i}' for i in vs(S)]) if S else '0'
 base=minimal_query(5000).replace('(check-sat)','')
 base+='\n'.join(f'(assert (> (* 50 {sm(ALL^S)}) 1))' for S in SUPPORTS)+'\n'
 mantel=[]
 for S in inds:
  T=ALL^(S|nbr(S))
  if T:mantel.append((S,T))
 def cell_smt(cell):
  if cell['kind']=='mantel':
   return f"(assert (or (< (* 50 {sm(cell['A'])}) 11) (< (* 2 (+ {sm(cell['A'])} {sm(cell['T'])})) 1)))"
  if cell['kind']=='anti_product':
   return f"(assert (or (< {sm(cell['A'])} {qval(F(cell['a0']))}) (< {sm(cell['T'])} {qval(F(cell['t0']))})))"
  I,j,A,B,C,D=cell['motif']
  if cell['kind']=='threshold':return cut_smt(cell)
  if cell['kind']=='clipped':
   a,b,c,d=map(sm,[A,B,C,D]);cc=[f'(< (* 10 {c}) 1)',f'(< (* 10 {d}) 1)']
   for t in [c,d]:cc +=[f'(< (* 10 (+ {a} (* 2 {t}))) 3)',f'(< (* 10 (+ {b} (* 2 {t}))) 3)',f'(< (* 5 (+ {a} {b} (* 2 {t}))) 2)']
   cc +=[f'(and (> {a} {c}) (> {b} {c}))']
  elif cell['kind']=='polygon':
   H=A|B;cc=[f'(> (+ (* {2*x} {sm(H)}) (* {y} (- 1 (* 2 {sm(H|D)})))) {2*z})' for x,y,z in polys[cell['facets']]['facets']]
  else:raise ValueError(cell['kind'])
  cc +=[f'(> (* 2 {sm(I)}) 1)',f'(< (* 2 (+ {sm(I)} w{j})) 1)']
  return '(assert (or '+' '.join(cc)+'))'
 def contains_cell(cell,w):
  if cell['kind']=='mantel':
   mass=lambda s:sum(w[i] for i in vs(s))
   return mass(cell['A'])>=F(11,50) and mass(cell['A'])+mass(cell['T'])>=F(1,2)
  if cell['kind']=='anti_product':
   mass=lambda s:sum(w[i] for i in vs(s))
   return mass(cell['A'])>=F(cell['a0']) and mass(cell['T'])>=F(cell['t0'])
  if cell['kind']=='threshold':return contains(cell,w)
  I,j,A,B,C,D=cell['motif'];m=lambda S:sum(w[i] for i in vs(S))
  if not m(I)<=F(1,2)<=m(I)+w[j]:return False
  a,b,c,d=map(m,[A,B,C,D])
  if cell['kind']=='clipped':return min(c,d)>=F(1,10) and min(a,b)<=c and all(a+2*t>=F(3,10) and b+2*t>=F(3,10) and a+b+2*t>=F(2,5) for t in [c,d])
  u=a+b;v=F(1,2)-a-b-d
  return all(nx*u+ny*v<=bb for nx,ny,bb in polys[cell['facets']]['facets'])
 def candidates(w):
  D=math.lcm(*[x.denominator for x in w]);a=[int(x*D) for x in w];mass=[0]*65536;en=[0]*65536
  for s in range(1,65536):
   bt=s&-s;i=bt.bit_length()-1;t=s^bt;mass[s]=mass[t]+a[i];en[s]=en[t]+2*a[i]*sum(a[j] for j in vs(t&N[i]))
  out=[];counts={'mantel':0,'clipped':0,'polygon8':0,'polygon32':0,'continuous_disk':0,'threshold':0};best=None
  for S,T in mantel:
   if 50*mass[S]>=11*D and 2*(mass[S]+mass[T])>=D:
    score=min(F(mass[S],D)-F(11,50),F(mass[S]+mass[T],D)-F(1,2))
    out.append({'kind':'mantel','A':S,'T':T,'score':str(score)});counts['mantel']+=1
  for mo in motifs:
   I,j,A,B,C,T=mo
   if not 2*mass[I]<=D<=2*(mass[I]+a[j]):continue
   aa,bb,cc,dd=[mass[s] for s in [A,B,C,T]];u=aa+bb;v2=D-2*(u+dd);assert v2>=0
   q=F(4*u*u+v2*v2,8*D*D)
   if best is None or q<F(best[0]):best=[str(q),*mo]
   if q<=F(1,25):counts['continuous_disk']+=1
   feas=min(F(D-2*mass[I],2*D),F(2*(mass[I]+a[j])-D,2*D))
   cl=min(aa,bb)<=cc and 10*min(cc,dd)>=D and all(10*(aa+2*z)>=3*D and 10*(bb+2*z)>=3*D and 5*(aa+bb+2*z)>=2*D for z in [cc,dd])
   if cl:
    sl=[F(cc,D)-F(1,10),F(dd,D)-F(1,10),F(cc-min(aa,bb),D)]
    for z in [cc,dd]:sl +=[F(aa+2*z,D)-F(3,10),F(bb+2*z,D)-F(3,10),F(aa+bb+2*z,D)-F(2,5)]
    score=min([feas,*sl]);out.append({'kind':'clipped','motif':list(mo),'score':str(score)});counts['clipped']+=1
   for n in [8,32]:
    fs=polys[n]['facets'];sl=[2*b*D-2*x*u-y*v2 for x,y,b in fs]
    if min(sl)<0:continue
    score=min([feas,*[F(z,2*D*(x+y)) for z,(x,y,b) in zip(sl,fs)]])
    out.append({'kind':'polygon','facets':n,'motif':list(mo),'score':str(score)});counts['polygon'+str(n)]+=1;break
  new,cont=generate_cuts(w,motifs)
  for cell in new:
   I,j,A,B,C,T=cell['motif'];vals=[F(mass[s],D) for s in [A,B,C,T]];ts=list(map(F,cell['thresholds']))
   score=min([v-t for v,t in zip(vals,ts)]+[vals[2]-vals[0],F(1,2)-F(mass[I],D),F(mass[I]+a[j],D)-F(1,2)])
   cell={**cell,'kind':'threshold','score':str(score)};out.append(cell)
  counts['threshold']=len(cont)
  out.sort(key=lambda c:(-F(c['score']),0 if c['kind']=='mantel' else 1 if c['kind']=='clipped' else 2 if c['kind']=='threshold' else 3,c.get('facets',0),c.get('motif',[c.get('A',0),c.get('T',0)])))
  picked=[];seen=set()
  for cell in out:
   key=('mantel',cell['A'],cell['T']) if cell['kind']=='mantel' else tuple(cell['motif'][:2])
   if key in seen:continue
   seen.add(key);picked.append(cell)
   if len(picked)>=8:break
  assert all(contains_cell(cell,w) for cell in picked)
  sharp=[];prod=[]
  for S,T in mantel:
   if 25000*mass[S]>=5429*D and 2*(mass[S]+mass[T])>=D:sharp.append([S,T,str(F(mass[S],D))])
   if 100*mass[S]*mass[T]-10*D*mass[T]>=4*D*D:prod.append([S,T,str(F(mass[S],D)),str(F(mass[T],D))])
  return picked,{'candidate_counts':counts,'best_AMGM_bound':best,'sharper_Mantel':sharp,'true_anticomplete_product':prod,'true_ordered_Q':str(F(en[ALL],D*D))}

 def persistent_backend(conn):
  lib=ct.CDLL('libz3.so.4');lib.Z3_mk_config.restype=ct.c_void_p;lib.Z3_mk_context.argtypes=[ct.c_void_p];lib.Z3_mk_context.restype=ct.c_void_p;lib.Z3_eval_smtlib2_string.argtypes=[ct.c_void_p,ct.c_char_p];lib.Z3_eval_smtlib2_string.restype=ct.c_char_p
  ctx=lib.Z3_mk_context(lib.Z3_mk_config());run=lambda text:lib.Z3_eval_smtlib2_string(ctx,text.encode()).decode().strip()
  run('(set-option :smt.arith.solver 2)\n'+base)
  seed=list(map(F,["447667/6000000","111/2000000","23/720","1079/18000","0","3/250","1356499/18000000","829501/18000000","1919/18000","259/3600","1093/9000","1919/18000","59/720","1093/9000","1/20","1/25"]))
  run('(push)\n'+'\n'.join(f'(assert (= w{i} {qval(seed[i])}))' for i in V))
  status=run('(check-sat)');assert status=='sat',status
  seed_model=run('(get-value ('+' '.join('w'+str(i) for i in V)+'))')
  run('(pop)');conn.send({'status':'initialized','seed_model':seed_model,'arithmetic_solver':2})
  while True:
   request=conn.recv()
   if request is None:break
   if request:run(request)
   status=run('(check-sat)');out={'status':status,'arithmetic_solver':2,'persistent':True}
   if status=='sat':out['rational_model']=run('(get-value ('+' '.join('w'+str(i) for i in V)+'))')
   elif status=='unknown':out['reason']=run('(get-info :reason-unknown)')
   conn.send(out)
 parent,child_conn=mp.Pipe();backend=mp.Process(target=persistent_backend,args=(child_conn,));backend.start()
 if not parent.poll(10):backend.terminate();backend.join();raise TimeoutError('persistent initialization')
 initialization=parent.recv();print('PERSISTENT_INITIALIZED='+json.dumps(initialization),flush=True)
 pending=''
 def solve(q):
  nonlocal pending
  parent.send(pending);pending=''
  if parent.poll(8):return parent.recv()
  backend.terminate();backend.join();return {'status':'unknown','reason':'8-second external hard timeout','persistent':True,'arithmetic_solver':2}

 cells=[];events=[];terminal='model_limit';start=time.monotonic()
 print('LAZY_DOMAIN='+json.dumps({'initial_query_bytes':len(base.encode()),'capacity_bank':False,'Mantel_candidate_family':len(mantel),'initial_Mantel_regions':0,'all_initial_motif_regions':0}),flush=True)
 for k in range(12):
  q=base+'\n'.join(cell_smt(c) for c in cells)+'\n(check-sat)\n';tt=time.monotonic();r=solve(q)
  e={'iteration':k,'query_sha256':sha(('(set-option :smt.arith.solver 2)\n'+q).encode()),'solver':r,'seconds':round(time.monotonic()-tt,3),'prior_cells':len(cells)};events.append(e)
  if r['status']!='sat':terminal=r['status'];print('LAZY_STEP='+json.dumps({'iteration':k,'status':terminal,'seconds':e['seconds']}),flush=True);break
  w=parsed_model(r['rational_model']);e['exact_replay']=minimal_audit(w,[],motifs,[],None);assert all(not contains_cell(c,w) for c in cells)
  new,diag=candidates(w);e['diagnostics']=diag
  for S,T,aa,tt in diag['true_anticomplete_product'][:3]:
   if len(new)>=8:break
   av,tv=F(aa),F(tt);aa0=av;tt0=1/(25*(av-F(1,10)))
   for den in [20,25,40,50,100,200,500,1000]:
    cand=F((av*den).numerator//(av*den).denominator,den)
    if cand>F(1,10) and 1/(25*(cand-F(1,10)))<=tv:aa0=cand;tt0=1/(25*(cand-F(1,10)));break
   assert not(S&nbr(S)) and not(T&(S|nbr(S))) and tt0*(aa0-F(1,10))==F(1,25)
   cell={'kind':'anti_product','A':S,'T':T,'a0':str(aa0),'t0':str(tt0)}
   assert contains_cell(cell,w);new.append(cell)
  print('LAZY_STEP='+json.dumps({'iteration':k,'status':'sat','seconds':e['seconds'],'prior_cells':len(cells),'candidate_counts':diag['candidate_counts'],'ordinary_best':e['exact_replay']['ordinary_best']}),flush=True)
  if not new:terminal='motif_family_gap';break
  if k==11 or time.monotonic()-start>100:terminal='model_limit';break
  assert all(c not in cells for c in new);e['new_cells']=new;cells.extend(new);pending='\n'.join(cell_smt(c) for c in new)
 if backend.is_alive():parent.send(None);backend.join(1)
 if backend.is_alive():backend.terminate();backend.join()
 receipt={'initialization':initialization,'target_verified':False,'terminal':terminal,'elapsed':round(time.monotonic()-start,3),'scope':'Finite lazy sufficient-region cover over original weak hypotheses, with all Mantel, optional product-grid and old near-cycle OR clauses omitted initially; Mantel regions added only when witnessed. No62k capacity bank. All SAT models and added cell memberships checked exactly. No global proof without checked UNSAT certificate.','C5_collar_kernel_run':47408586966,'pending_Lean_bridges':['finite motif graph catalog and selector/polygon bridges'],'polygons':polys,'cells':cells,'events':events}
 raw=json.dumps(receipt,indent=2)+'\n';gz=gzip.compress(raw.encode(),mtime=0);b64=base64.b64encode(gz).decode();chunks=[b64[i:i+8000] for i in range(0,len(b64),8000)]
 header={'raw_bytes':len(raw.encode()),'raw_sha256':sha(raw.encode()),'gzip_bytes':len(gz),'gzip_sha256':sha(gz),'chunks':len(chunks),'summary':{'terminal':terminal,'models':sum('exact_replay'in e for e in events),'cells':len(cells),'elapsed':receipt['elapsed']}}
 print('LAZY_HEADER='+json.dumps(header),flush=True)
 while True:
  cmd=input()
  if cmd=='quit':break
  if cmd=='header':print('LAZY_HEADER='+json.dumps(header),flush=True)
  elif cmd.startswith('get '):
   i=int(cmd[4:]);print('LAZY_CHUNK='+json.dumps({'index':i,'data':chunks[i]}),flush=True)
  else:print('LAZY_ERROR=use header, get INDEX, or quit',flush=True)
 print('LAZY_DONE',flush=True)
if __name__=='__main__':
 settings=termios.tcgetattr(0);settings[3]&=~(termios.ECHO|termios.ICANON);termios.tcsetattr(0,termios.TCSANOW,settings)
 run()
