"""Independent bounded classification, by a mediant (Farey) tree rather than convergents."""
from math import gcd,isqrt
import json,argparse
def fifthfloor(n):
 x=1<<((n.bit_length()+4)//5)
 while True:
  y=(4*x+n//x**4)//5
  if x<=y:break
  x=y
 assert x**5<=n<(x+1)**5
 return x
def classify(a,b,cap):
 assert 1<=a<b<=12*a and gcd(a,b)==1
 S=1<<(2*cap.bit_length()+24)
 L=fifthfloor(b*S**5//a)
 assert a*L**5 < b*S**5 < a*(L+1)**5
 found=set(); count=steps=0;h=1
 while h<=cap:
  # |p/q - root|<22/q²; |p/q - L/S|<23/h².
  assert h*h<S
  den=S*h*h;lo=L*h*h-23*S;hi=L*h*h+23*S
  stack=[(1,1,2,1)]
  while stack:
   p0,q0,p1,q1=stack.pop();p,q=p0+p1,q0+q1
   if q>min(2*h-1,cap):continue
   steps+=1
   v=p*den
   if v>lo*q:stack.append((p0,q0,p,q))
   if v<hi*q:stack.append((p,q,p1,q1))
   if not (h<=q and lo*q<v<hi*q):continue
   count+=1
   A=a*p**5-b*q**5;B=-5*(a*p**3-b*q**3);C=4*(a*p-b*q)
   assert A!=0
   H=B*B-4*A*C
   if H<0:continue
   d=isqrt(H)
   if d*d!=H:continue
   for t in {d,-d}:
    u,r=divmod(t-B,2*A)
    if r or u<=0:continue
    c=isqrt(u);x,y=q*c,p*c
    if c*c==u and 3<=x<=cap:
     assert a*y*(y*y-1)*(y*y-4)==b*x*(x*x-1)*(x*x-4)
     found.add((x,y))
  h*=2
 return dict(equation=f'{a}F(y)={b}F(x)',early_center_cap=str(cap),mediants_examined=steps,
             primitive_directions_tested=count,positive_center_solutions=sorted(found),
             binomial_index_pairs=[[x+2,y+2] for x,y in sorted(found)])
if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('a',type=int);pa.add_argument('b',type=int);pa.add_argument('digits',type=int)
 t=pa.parse_args();print(json.dumps(classify(t.a,t.b,10**t.digits),indent=2))
