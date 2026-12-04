"""Independently check immutable target bytes and integer witness bookkeeping."""
from pathlib import Path
from hashlib import sha256, sha1
import json, re, zipfile
D=Path(__file__).resolve().parent
W=D.parent
V=W/'final-forest-v2'
T='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1'
A='OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1.H1'
f='proofs/'+T+'.lean'; b=(V/f).read_bytes();s=b.decode();h=sha256(b).hexdigest();blob=sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert (len(b),h,blob)==(175013,'552563c2a5f9d3b62f95531c38c10bb7cb08e8f88d8d56d24052f52dc6bbf8e0','8051d57f78017acee440ffdb93f5b04b6ac73cf2')
assert s.count('theorem OMA.solution : '+A+' := by')==1
qids=[7321,7561,7817,7841,7873,8513,8761,9433,9473,9497,9833]
qtext='['+', '.join(str(i) for i in qids)+']'
rhs=s[s.index('theorem OMA.solution :'):]
parent=(W/'ancestors'/(T[:-3]+'.lean')).read_bytes()
pblob=sha1(b'blob '+str(len(parent)).encode()+b'\0'+parent).hexdigest()
assert pblob=='6cec41e37edeaf20107c836a5a1753887fd4a031'
H=parent.decode().split('def H1 : Prop :=\n',1)[1].split('\n\n',1)[0]
assert qtext in H and qtext in rhs and 'refine ⟨15682,' in rhs
calls=re.findall(r'^  · exact (?:OMA\.W35\.)?(\S+)(.*)',rhs,re.M)
assert len(calls)==len(qids)
checked=[]
for q,(fn,args) in zip(qids,calls):
 if q in (7321,7841):assert fn=='w35_common_forest_forbidden' and f'(d := {2*q})' in args
 elif q in (7561,7817,9497):assert fn==f'w35_direct_{q}_elim' and args.strip()=='hx hd'
 else:assert fn==f'w35_k_q{q}' and args.strip()=='hP E hD'
 checked.append([q,fn])
roots={7873:26384897608780675717,8513:5634005557,8761:724581098257,9433:18790537,9473:1482388249878475515955261,9833:2715677941}
edges={7873:[(roots[7873],13),(roots[7873],307)],8513:[(roots[8513],2817002779),(2817002779,21013),(2817002779,6703),(6703,419)],8761:[(roots[8761],243638567)],9433:[(roots[9433],722713),(722713,361357),(361357,180679),(180679,4517)],9473:[],9833:[(roots[9833],3107183)]}
collisions={7873:(13,307,7),8513:(21013,419,7),9833:(roots[9833],3107183,19)};squares={8761:(243638567,3),9433:(4517,3),9473:(roots[9473],13)}
for q,p in roots.items():
 assert pow(2,2*q,p)==p-1
 assert all((a+1)%c==0 for a,c in edges[q])
 if q in collisions:
  a,b0,c=collisions[q];assert a!=b0 and all((x+1)%c==0 for x in (a,b0))
 else:
  a,c=squares[q];assert (a+1)%(c*c)==0
direct={7561:62316484753152755110085801,7817:12173340216125135607557957,9497:2098781476672189534162571189}
for q,r in direct.items():assert q%2 and pow(2,2*q,r)==r-1 and r%3==2 and r%5!=0
for e,r in [(14643,7),(14644,3),(15683,6167864008544327737),(15684,3)]:assert 1<r<(1<<e)-1 and pow(2,e,r)==1
for d in (14642,15682):assert (pow(2,d,25)+1)%25==5
assert 'Full Apache-2.0 text accompanies' in s and 'DOI 10.5281/zenodo.24734755' in s
rawzip=W/'hargrave-primary/erdos1052-v6.zip'
with zipfile.ZipFile(rawzip) as z:assert 'License: text CC BY 4.0; Lean and Python sources Apache-2.0.' in z.read('STATEMENT.md').decode()
out={'scope':'source and finite arithmetic review only','checked_assembly':h,'git_blob':blob,'bytes':len(b),'target':T,'type':A,'source_path':f,'primary_parent_blob':pblob,'primary_parent_sha256':sha256(parent).hexdigest(),'h1_exact_body_sha256':sha256(H.encode()).hexdigest(),'dispatch':checked,'seed_roots':roots,'forced_divisor_edges':edges,'distinct_parent_collisions':collisions,'square_divisors':squares,'direct_witnesses':direct,'witness_natural_bound':15682,'official_checked':False,'publication_ready':False,'reviewer_role':'integrator and component coauthor; separate nonauthor review required'}
(D/'arithmetic-and-identity.json').write_text(json.dumps(out,indent=2)+'\n')
print(h,len(calls),'integer checks passed')
