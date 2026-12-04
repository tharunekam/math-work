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

SEED_RECEIPT_BASE64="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"
def make_polygon():
 radius=F(7071,25000);points=[];facets=[]
 for k in range(33):
  t=F(k,32);points.append((radius*(1-t*t)/(1+t*t),radius*2*t/(1+t*t)))
 assert points[0]==(radius,0) and points[-1]==(0,radius)
 assert all(x*x+y*y==radius*radius<F(2,25) for x,y in points)
 for (x,y),(u,v) in zip(points,points[1:]):
  nx,ny,b=v-y,x-u,x*v-u*y
  assert min(nx,ny,b)>0 and nx*x+ny*y==b==nx*u+ny*v
  den=math.lcm(nx.denominator,ny.denominator,b.denominator);nums=[int(z*den) for z in [nx,ny,b]];g=math.gcd(*nums);facets.append([z//g for z in nums])
  assert all(F(A)*p+F(B)*q<=C for p,q in points for A,B,C in [facets[-1]])
 return {'radius':str(radius),'norm_squared':str(radius*radius),'ordinary_cost_upper':str(radius*radius/2),'ordinary_strict_gap':str(F(1,25)-radius*radius/2),'points':[[str(a),str(b)] for a,b in points],'facets':facets,'vertex_order':'positive x-axis to positive y-axis','facet_convention':'A*u+B*v<=C','determinants_positive':True}
def run(P):
 prior=json.loads(gzip.decompress(base64.b64decode(SEED_RECEIPT_BASE64)));cuts=prior['new_regions']
 for cut in cuts:verify_cut(cut)
 motifs=sorted({(I,j,min(A,B),max(A,B),C,D) for I,j,A,B,C,D in enumerate_motifs()})
 profiles=[list(map(F,p)) for p in PROFILES];base=build_seed(P,motifs,profiles)
 base+='\n'.join(cut_smt(c) for c in cuts)+'\n'
 polygon=make_polygon();facets=polygon['facets']
 pm={}
 for I,j,A,B,C,D in motifs:pm.setdefault((I,j,A|B,D),(I,j,A,B,C,D))
 poly_motifs=list(pm.values())
 inds=[k for k in range(1,65536) if not(k&nbr(k))];maxI=[k for k in inds if all(k>>i&1 or k&N[i] for i in V)]
 defs=[];used={}
 def m(S):
  if not S:return '0'
  if S not in used:used[S]='z'+str(S);defs.append(f'(define-fun z{S} () Real '+plus([f'w{i}' for i in vs(S)])+')')
  return used[S]
 adds=[];mantel_count=0
 for S in inds:
  T=ALL^(S|nbr(S))
  if not T:continue
  adds.append(f'(assert (or (< (* 50 {m(S)}) 11) (< (* 2 (+ {m(S)} {m(T)})) 1)))');mantel_count+=1
 for I,j,A,B,C,D in motifs:
  a,b,c,d=map(m,[A,B,C,D])
  clauses=[f'(< (* 10 {c}) 1)',f'(< (* 10 {d}) 1)']
  for t in [c,d]:
   clauses +=[f'(< (* 10 (+ {a} (* 2 {t}))) 3)',f'(< (* 10 (+ {b} (* 2 {t}))) 3)',f'(< (* 5 (+ {a} {b} (* 2 {t}))) 2)']
  clauses +=[f'(and (> {a} {c}) (> {b} {c}))',f'(> (* 2 {m(I)}) 1)',f'(< (* 2 (+ {m(I)} w{j})) 1)']
  adds.append('(assert (or '+' '.join(clauses)+'))')
 for I,j,A,B,C,D in poly_motifs:
  H=A|B
  clauses=[f'(> (* 2 {m(I)}) 1)',f'(< (* 2 (+ {m(I)} w{j})) 1)']
  for nx,ny,bb in facets:
   clauses.append(f'(> (+ (* {2*nx} {m(H)}) (* {ny} (- 1 (* 2 {m(H|D)})))) {2*bb})')
  adds.append('(assert (or '+' '.join(clauses)+'))')
 base+='\n'.join(defs+adds)+'\n'
 def audit_extra(w):
  den=math.lcm(*[x.denominator for x in w]);a=[int(x*den) for x in w];mass=[0]*65536
  for s in range(1,65536):
   bit=s&-s;mass[s]=mass[s^bit]+a[bit.bit_length()-1]
  sharpen=[];product=[]
  for S in inds:
   T=ALL^(S|nbr(S))
   assert 50*mass[S]<11*den or 2*(mass[S]+mass[T])<den
   if 25000*mass[S]>=5429*den and 2*(mass[S]+mass[T])>=den:sharpen.append([S,T,str(F(mass[S],den)),str(F(mass[S]+mass[T],den))])
   if 100*mass[S]*mass[T]-10*den*mass[T]>=4*den*den:product.append([S,T,str(F(mass[S],den)),str(F(mass[T],den))])
  for I,j,A,B,C,D in motifs:
   if not 2*mass[I]<=den<=2*(mass[I]+a[j]):continue
   aa,bb,cc,dd=[mass[s] for s in [A,B,C,D]]
   passes=10*min(cc,dd)>=den and min(aa,bb)<=cc and all(10*(aa+2*t)>=3*den and 10*(bb+2*t)>=3*den and 5*(aa+bb+2*t)>=2*den for t in [cc,dd])
   assert not passes
  continuous=[];best=None
  for I,j,A,B,C,D in poly_motifs:
   if not 2*mass[I]<=den<=2*(mass[I]+a[j]):continue
   H=A|B;u=mass[H];v2=den-2*mass[H|D]
   assert u>=0 and v2>=0
   assert any(2*nx*u+ny*v2>2*bb*den for nx,ny,bb in facets)
   val=F(4*u*u+v2*v2,8*den*den)
   record=[str(val),I,j,A,B,C,D,str(F(u,den)),str(F(v2,2*den))]
   if best is None or val<F(best[0]):best=record
   if val<=F(1,25):continuous.append(record)
  new,cont=generate_cuts(w,motifs)
  return {'all_Mantel_clipped_and_polygon_guards_exactly_checked':True,'sharper_Mantel_witnesses':sharpen,'true_anticomplete_product_witnesses':product,'best_AMGM_motif':best,'continuous_disk_witness_count':len(continuous),'continuous_disk_witnesses':continuous[:5],'asymmetric_threshold_profiles':cont,'suggested_new_regions':new}
 results=[];print('POLYGON_CATALOG='+json.dumps(polygon),flush=True)
 print('STRONG_DOMAIN='+json.dumps({'bytes':len(base.encode()),'mantel_guards':mantel_count,'clipped_regions':len(motifs),'polygon_regions':len(poly_motifs),'facets':len(facets),'prior_new_regions':len(cuts)}),flush=True)
 for alpha in [None,F(7,20),F(9,25)]:
  extra='' if alpha is None else '\n'.join('(assert (<= '+plus([f'w{i}' for i in vs(n)])+' '+qval(alpha)+'))' for n in maxI)
  q=base+extra+'\n(check-sat)\n';t=time.monotonic();r=bounded_solve(q)
  r.update({'alpha':str(alpha),'query_sha256':sha(q.encode()),'seconds':round(time.monotonic()-t,3)})
  if r['status']=='sat':
   w=parsed_model(r['rational_model']);r['exact_replay']=exact_audit(w,P,motifs,profiles,alpha)
   assert all(not contains(c,w) for c in cuts);r['extra_replay']=audit_extra(w)
  results.append(r)
  print('STRONG_RESULT='+json.dumps({'alpha':str(alpha),'status':r['status'],'seconds':r['seconds'],'ordinary_best':r.get('exact_replay',{}).get('ordinary_best'),'disk_witness_count':r.get('extra_replay',{}).get('continuous_disk_witness_count'),'asymmetric_count':len(r.get('extra_replay',{}).get('asymmetric_threshold_profiles',[])),'sharper_Mantel_count':len(r.get('extra_replay',{}).get('sharper_Mantel_witnesses',[])),'true_product_count':len(r.get('extra_replay',{}).get('true_anticomplete_product_witnesses',[]))}),flush=True)
  if r['status']=='unsat' and alpha is None:break
 receipt={'target_verified':False,'scope':'Exact strengthened original-domain linear cover pilot. Every SAT model is replayed against all encoded necessary exclusions. Global UNSAT, if observed, would still need an independently checked solver certificate. No full-support or strict-perturbation assumption.','kernel_verified_C5_collar_run':47408586966,'pending_lean_bridges':['Clipped-pair min-selector and canonical motif graph bridge','Rational disk polygon and canonical AM-GM bridge'],'base_bank_blob':'b319d89e3baeab95c2da19511fa62515c154dc83','adaptive_seed_receipt_blob':'c27a02c4d2f1f2dc023cbf9d1f5ceb3ce7c3df4b','mantel_threshold':'11/50','mantel_guards':mantel_count,'clipped_regions':len(motifs),'polygon_regions':len(poly_motifs),'polygon':polygon,'results':results}
 raw=json.dumps(receipt,indent=2)+'\n';gz=gzip.compress(raw.encode(),compresslevel=9,mtime=0);b64=base64.b64encode(gz).decode();chunks=[b64[i:i+8000] for i in range(0,len(b64),8000)]
 header={'raw_bytes':len(raw.encode()),'raw_sha256':sha(raw.encode()),'gzip_bytes':len(gz),'gzip_sha256':sha(gz),'chunks':len(chunks),'summary':[(r['alpha'],r['status']) for r in results]}
 print('STRONG_HEADER='+json.dumps(header),flush=True)
 while True:
  cmd=input()
  if cmd=='quit':break
  if cmd=='header':print('STRONG_HEADER='+json.dumps(header),flush=True)
  elif cmd.startswith('get '):
   i=int(cmd[4:]);print('STRONG_CHUNK='+json.dumps({'index':i,'data':chunks[i]}),flush=True)
  else:print('STRONG_ERROR=use header, get INDEX, or quit',flush=True)
 print('STRONG_DONE',flush=True)
if __name__=='__main__':
 if sys.argv[1]=='--stdin-base64':
  settings=termios.tcgetattr(0);settings[3]&=~(termios.ECHO|termios.ICANON);termios.tcsetattr(0,termios.TCSANOW,settings)
  print('READY_FOR_BANK',flush=True);b=base64.b64decode(sys.stdin.read(int(sys.argv[2])))
 else:b=Path(sys.argv[1]).read_bytes()
 P=json.loads(gzip.decompress(b));run(P)
