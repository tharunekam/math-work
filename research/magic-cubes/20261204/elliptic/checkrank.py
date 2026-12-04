from group import *
from sympy import integer_nthroot
from collections import Counter

def mult(a,n):
 if n<0:return mult(neg(a),-n)
 if n==0:return None
 p=mult(a,n//2);p=plus(p,p);return plus(p,a) if n%2 else p

count=Counter();proof=[]
for row in open(sys.argv[1]):
 k,u,v,t,U,V,T,E,A,m,n=map(int,row.split());a,c=F(u,t),F(v,t);b,d=F(U,T),F(V,T);e=F(E,A);gap=b**3-a**3
 Q=plus(mult(fromroots(a,b,gap),m),mult(fromroots(c,d,gap),n));ext=toroots(Q,gap)
 if ext is None:count['infinity or chart pole']+=1;continue
 g,h=ext
 if min(g,h)<=0:count['nonpositive']+=1;continue
 if len({a,b,c,d,e,g,h})<7:count['repeat']+=1;continue
 Z=g**3+e**3-a**3;r,ok=integer_nthroot(Z.numerator,3) if Z>0 else (0,False);s,ok2=integer_nthroot(Z.denominator,3)
 if not (ok and ok2):count['not positive rational cube']+=1;continue
 print('HIT',row.strip(),F(r,s));count['candidate']+=1
print(count)
