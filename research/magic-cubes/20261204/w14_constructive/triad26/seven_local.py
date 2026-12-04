"""Derive the complete allowed local image of the rank-seven axis."""
from local_lattice import *
from math import prod
def addp(P,Q,p):
 if P is None:return Q
 if Q is None:return P
 x,y=P;u,v=Q
 if x==u and (y+v)%p==0:return None
 m=(3*x*x*pow(2*y,-1,p) if x==u else (y-v)*pow(x-u,-1,p))%p
 z=(m*m-x-u)%p;return z,(m*(x-z)-y)%p
def main():
 r=7;D=ds[7];q=json.loads((h/'base7.json').read_text());org=[tuple(map(F,l)) for l in q['ordinary']];u=Matrix([[int(t) for t in z.split(',')] for z in (h/'gram7.log').read_text().splitlines()[0].strip('[]').split(';')]);gens=[lin(org,u[:,i]) for i in range(7)]
 def red(v,p):return v.numerator*pow(v.denominator,-1,p)%p
 def redp(P,p):
  x,y=P
  if p==2:
   xm=x/4;ym=(y-4)/8
   if xm.denominator%2==0:return 0
   return 1+red(ym,2)
  if x.denominator%p==0:return None
  return red(x,p),red(y,p)
 g=[tuple(redp(P,p) for p in (2,5,37)) for P in gens];states=[(0,None,None)];v0=[(0,)*7];ids={states[0]:0};rels=[];i=0
 while i<len(states):
  s=states[i];coef=v0[i]
  for j,(a,b,c) in enumerate(g):
   t=((s[0]+a)%3,addp(s[1],b,5),addp(s[2],c,37));v=list(coef);v[j]+=1
   k=ids.get(t)
   if k is None:
    k=len(states);states.append(t);v0.append(tuple(v));ids[t]=k
   rels.append([x-y for x,y in zip(v,v0[k])])
  i+=1
 gg=[]
 for i,(e,a,b) in enumerate(states):
  if e or a is None or a[1] or b is None:continue
  x,y=b;num=(36*D+y)%37;den=(36*D-y)%37
  if pow(num,3,37)==pow(den,3,37) and den:gg.append(i)
 H=hermite_normal_form(Matrix(rels).T).T
 assert abs(H.det())==len(states)
 # Every allowable state has pair-independent order dividing six.
 print('rank7 image order',len(states),'allowed states',len(gg),[(i,states[i],v0[i]) for i in gg],flush=True)
 (h/'local7.json').write_text(json.dumps(dict(order=len(states),kernel=[[int(a) for a in row] for row in H.tolist()],representatives=[v0[i] for i in gg],states=[states[i] for i in gg]))+'\n')
if __name__=='__main__':main()
