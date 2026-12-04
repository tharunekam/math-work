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

import time
P=json.loads(gzip.decompress(Path(sys.argv[1]).read_bytes()))
supports=[879,891,951,957,1005,1754,1902,1914,1980,2028,2415,2427,2487,2493,2541,2550,3286,3794,3942,3954,4068,4719,4731,4791,4797,4827,4845,6255,6267,6327,6333,6381,7247,7319,7325,7373,7827,7833,7881,8662,9039,9111,9117,9165,9438,10062,10140,10188,12506,12754,13203,13209,13257,14446,14458,14524,14572,14694,14706,14820,15438,15516,15564,20294,20420,24216,24264,26438,26564,29479,29491,29497,31015,31027,31033,31896,31944,36647,36659,36665,40487,40499,40505,42904,42952,45976,46024,47430,47556,48198,48324,52999,55096,56583,56888,59328,60167,61120,62264,62912,63751,64056,64704]
print("LOADED",len(P),len(supports),flush=True)
base=global_query(P,18000).replace("(check-sat)","")
sm=lambda n:'(+ '+' '.join(f'w{i}' for i in vs(n))+')'
collar="\n".join(f"(assert (> (* 50 {sm(65535^S)}) 1))" for S in supports)
maxI=[n for n in range(1,65536) if not(n&nbr(n)) and all(n>>i&1 or n&N[i] for i in V)]
for al in [None,F(7,20),F(9,25)]:
 extra=collar
 if al:extra+="\n"+"\n".join(f"(assert (<= (* {al.denominator} {sm(n)}) {al.numerator}))" for n in maxI)
 q=base+extra+"\n(check-sat)\n";t=time.time()
 rr=solver(q);rr.update({"alpha":str(al),"profiles":len(P),"collar_supports":len(supports),"seconds":time.time()-t,"query_sha256":sha(q.encode())})
 print(json.dumps(rr),flush=True)
