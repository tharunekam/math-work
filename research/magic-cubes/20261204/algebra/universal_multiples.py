import sympy as s
v=s.symbols('v');D=v*(1-v)
P=(-4*D,4*D*(2*v-1))
def add(P,Q):
 if P is None:return Q
 if Q is None:return P
 x,y=P;u,w=Q
 if x==u and s.factor(y+w)==0:return None
 m=s.factor(3*x*x/(2*y) if x==u else (w-y)/(u-x))
 a=s.factor(m*m-x-u)
 b=s.factor(m*(x-a)-y)
 return a,b
def val(n):
 if n<0:
  x,y=val(-n);return x,-y
 if n==1:return P
 a=val(n//2);b=add(a,a);return b if n%2==0 else add(b,P)
if __name__=='__main__':
 fs={}
 for n in [-5,-2,4,7]:
  p=val(n)
  B=s.factor((p[1]+4*D)/(8*D));e=s.factor(B-v)
  num,den=s.fraction(e)
  fac=s.factor_list(num)[1]
  print(n,'factors',[(s.degree(a,v),m,str(a) if s.degree(a,v)<=5 else '') for a,m in fac],flush=True)
  fs[n]=e
 for a,b in [(-2,4),(-2,-5),(-5,4),(4,7)]:
  frac=s.factor(fs[a]/fs[b]);num,den=s.fraction(frac)
  rep=s.factor(s.prod(f**(n%3) for f,n in s.factor_list(num)[1])/s.prod(f**(n%3) for f,n in s.factor_list(den)[1]))
  print(a,b,'reduced',s.factor_list(num)[0]/s.factor_list(den)[0],len(str(rep)),rep,flush=True)
