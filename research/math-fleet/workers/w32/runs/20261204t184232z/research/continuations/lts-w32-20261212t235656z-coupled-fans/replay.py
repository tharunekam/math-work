import json,math,collections,sys
from fractions import Fraction

def replay(rows):
 out=[]
 for r in rows:
  P=math.prod(p**r['k'] for p in r['ps']); Q=math.prod(p**r['k'] for p in r['qs']);M=P*Q
  A=[(x//Q,y//Q) for x,y in r['A']]; B=[(x//P,y//P) for x,y in r['B']]
  assert [(Q*x,Q*y) for x,y in A]==[tuple(a) for a in r['A']];assert [(P*x,P*y) for x,y in B]==[tuple(b) for b in r['B']]
  def N(z):return z[0]**2+z[1]**2
  assert all(N(a)%P==0 for a in A) and all(N(b)%Q==0 for b in B)
  S=[N(a)//P for a in A];T=[N(b)//Q for b in B]
  matrix=[[Q*s+P*t-2*(a[0]*b[0]+a[1]*b[1]) for b,t in zip(B,T)] for a,s in zip(A,S)]
  counts=collections.Counter(l for row in matrix for l in row);f=r['final'];assert len(counts)==f['K'] and math.gcd(*counts)==f['gcd'] and sum(v*v for v in counts.values())==f['energy']; assert min(map(lambda row:len(set(row)),matrix))==f['minA'];assert min(len(set(col)) for col in zip(*matrix))==f['minB'];
  assert max([Q*Q*N(a) for a in A]+[P*P*N(b) for b in B])==int(f['R2']);assert f['subperiod']
  labeltypes=collections.defaultdict(set)
  for i,row in enumerate(matrix):
   for j,l in enumerate(row):labeltypes[l].add((S[i],T[j]))
  certs=0;crosspins=[];maxfiber=[];crossrad=[]
  for pins,pt,tt,rows_,P_,Q_ in [(A,S,T,matrix,P,Q),(B,T,S,list(zip(*matrix)),Q,P)]:
   pin_count=0;mf=0;mr=0
   for pin,s,row in zip(pins,pt,rows_):
    d=math.gcd(*pin);step=2*d//math.gcd(2*d,P_);groups=collections.defaultdict(list)
    for l,t in zip(row,tt):groups[l].append(t)
    pin_count+=any(len(set(v))>1 for v in groups.values())
    for v in groups.values():
     mf=max(mf,len(v));mr=max(mr,len(set(v)));assert max(collections.Counter(v).values())<=2
     for t in v:
      assert (t-v[0])%step==0
      assert P_*(t-v[0])**2<=16*s*Q_*r['r']**2
      certs+=1
   crosspins.append(pin_count);maxfiber.append(mf);crossrad.append(mr)
  out.append(dict(n=len(A),K=len(counts),edges=len(A)*len(B),cross_labels=sum(len(v)>1 for v in labeltypes.values()),crosspins=crosspins,maxfiber=maxfiber,maxrad=crossrad,certificates=certs))
 return out
if __name__=='__main__':print(json.dumps(replay(json.load(open(sys.argv[1]))),indent=2))
