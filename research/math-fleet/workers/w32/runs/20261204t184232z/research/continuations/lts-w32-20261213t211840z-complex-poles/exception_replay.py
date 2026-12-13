import itertools,collections
import sympy as s
X=s.symbols('X',real=True);I=s.I
z=[j+I*(j*j+1) for j in range(1,4)]; S=[s.prod(X-q for k,q in enumerate(z) if k!=j) for j in range(3)]
A=[];B=[]
for word in itertools.product([0,1,I],repeat=3):
 (B if sum(d!=0 for d in word)%2 else A).append(word)
B.pop(); groups=collections.defaultdict(dict)
for a,b in itertools.product(A,B):
 d=[x-y for x,y in zip(a,b)]; f=s.expand(sum(u*v for u,v in zip(d,S))); h=s.expand(f*s.conjugate(f)); key=tuple(s.Poly(h,X).all_coeffs()); L=int(h.subs(X,0));groups[L].setdefault(key,(a,b,f))
print('actual',len(groups),'formal',sum(map(len,groups.values())))
for L, vals in groups.items():
 if len(vals)>1:
  print('L',L)
  for key,(a,b,f) in vals.items():
   pa=s.expand(sum(u*v for u,v in zip(a,S))).subs(X,0);pb=s.expand(sum(u*v for u,v in zip(b,S))).subs(X,0)
   print('a',a,'b',b,'point',pa,pb,'f',f,'norm coeff',key)
