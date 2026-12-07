"""Independently join genuinely sharp physical responses to a specified strict large cone."""
from pathlib import Path
import numpy as np,itertools,json,sys
from fractions import Fraction as Q
P=Path(__file__).resolve().parent
source,prior_path,strict_path,packet_file=map(Path,sys.argv[1:]);packet=json.loads(packet_file.read_bytes());assert packet['strict_prior']==strict_path.name;g=json.loads((source/'original.json').read_bytes());V=np.array(g['V'],dtype=np.int64);W=V.sum(1);G=np.array([[b>>i&1 for i in range(16)]for b in g['G']]);q=np.array([j for k,j in g['mixture']]*2,dtype=np.int64);q0=int(q.sum());K=len(q);perm=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15];vi={tuple(w):i for i,w in enumerate(V)};R=np.array([vi[tuple(w[perm])]for w in V])
old=np.array(sorted(set(range(len(V)))-set(json.loads(prior_path.read_bytes())['omitted'])))
base=np.memmap(source/'rows.u16',mode='r',dtype='<u2',shape=(len(V),7,16))
oldH=np.concatenate((base[old],base[R[old]][:,:,perm]),axis=1);oldA=(oldH@G).astype(np.int16)
prior=json.loads(strict_path.read_bytes())['cases']
def terms(item,sharp):
 w=V[item['ray']];m=int(w.sum());d=int(item['d']);F=np.zeros(K,dtype=np.int64);H=np.zeros((K,16),dtype=np.int64)
 for t,pr,z in item['conditional']:
  z=np.array(z,dtype=np.int64);assert 0<=t<K and pr>0 and np.all(z>=0)and np.all(z<=2*w)and z.sum()==m
  if sharp:assert 25*int(z@G@z)==4*m*m
  F[t]+=pr;H[t]+=pr*z
 assert all(F==d);return H,d,m
prior_means=[];prior_den=[];wi=[]
for r in prior:
 a,b,c=terms(r,False);prior_means.append(a@G);prior_den.append(b);wi.append(c)
newA=np.array(prior_means);den_array=np.array(prior_den,dtype=np.int64);wi=np.array(wi,dtype=np.int64)
accepted=[];rows=[]
assert len(set(r['ray']for r in packet['responses']))==len(packet['responses'])
old_indices=set(old)|{r['ray']for r in prior}
for item in packet['responses']:
 assert item['ray']not in old_indices
 H,d,m=terms(item,True)
 assert 29*int(W.max())**2*d*q0*int(max(den_array))<2**62
 cross_old=4*W[old]*m*d*q0-25*np.einsum('tij,ij->t',oldA,H*q[:,None],dtype=np.int64)
 cross_new=4*wi*m*d*q0*den_array-25*np.einsum('tij,ij->t',newA,H*q[:,None],dtype=np.int64)
 assert min(cross_old)>=0 and min(cross_new)>=0
 accepted.append((item,H,d,m));rows.append(dict(ray=item['ray'],min_old=int(min(cross_old)),min_extended=int(min(cross_new))))
def residue(a,b):
 _,X,d,m=a;_,Y,e,n=b
 return 4*m*n*q0*d*e-25*int(((X@G)*Y*q[:,None]).sum())
bad={(i,j)for i,j in itertools.combinations(range(len(accepted)),2)if residue(accepted[i],accepted[j])<0}
maxsets=[]
for sz in range(len(accepted),-1,-1):
 for st in itertools.combinations(range(len(accepted)),sz):
  if not any(a in st and b in st for a,b in bad)and not any(set(st)<set(s)for s in maxsets):maxsets.append(st)
def same5(vertices):
 ar=np.array([V[k]for k in vertices]);supp=ar.sum(0)>0;groups={}
 for i in np.flatnonzero(supp):groups.setdefault(tuple(G[i,supp]),[]).append(i)
 b=list(groups.values())
 if len(b)!=5:return False
 f=[c[0]for c in b];A=G[np.ix_(f,f)]
 return all(A.sum(1)==2)and not A.trace() and all((G[np.ix_(c,d)]==A[i,j]).all()for i,c in enumerate(b)for j,d in enumerate(b)) and all((5*ar[:,c].sum(1)==ar.sum(1)).all()for c in b)
stats=[]
for st in maxsets:
 null=[]
 for k in range(len(st),0,-1):
  for cell in itertools.combinations(st,k):
   if all(residue(accepted[i],accepted[j])==0 for i,j in itertools.combinations(cell,2)) and not any(set(cell)<set(q)for q in null):null.append(cell)
 balanced=all(same5([accepted[i][0]['ray']for i in cell])for cell in null)
 stats.append(dict(cases=[accepted[i][0]['ray']for i in st],rank16_generators=len(old)+len(prior)+len(st),zero_cliques=[[accepted[i][0]['ray']for i in cell]for cell in null],balanced=balanced))
assert stats==packet['regions'] and all(r['balanced']for r in stats)
print(json.dumps(dict(singletons=rows,cliques=stats),indent=2))
