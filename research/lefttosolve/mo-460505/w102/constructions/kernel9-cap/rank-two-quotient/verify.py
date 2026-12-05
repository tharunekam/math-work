from itertools import product,combinations
F=list(product(range(3),repeat=2));T=((1,0),(0,1),(1,1),(1,2))
def plus(x,y):return tuple((a+b)%3 for a,b in zip(x,y))
def neg(x):return tuple(-a%3 for a in x)
def mul(x,y):return ((x[0]*y[0]-x[1]*y[1])%3,(x[0]*y[1]+x[1]*y[0])%3)
def power(x,n):
 r=(1,0)
 for _ in range(n):r=mul(r,x)
 return r
def inv(x):return power(x,7)
def canon(x):return min(x,neg(x))
def orbit(i,b,g):
 t=T[i//27];d=(i%27)//9;c=(i%3,(i%9)//3)
 for u in F:
  h=plus(c,neg(mul(mul(u,u),inv(t))))
  if b:h=plus(h,mul(power(u,3),power(t,6)))
  r=(d+g*2*mul(u,power(t,2))[0])%3
  yield canon(h+(r,)+u+t)
def iscap(points):
 S=set(points)
 return len(S)==len(points) and all(canon(plus(x,y)) not in S and canon(plus(x,neg(y))) not in S for x,y in combinations(S,2))
H=sorted({canon(x+(0,)*4) for x in product(range(3),repeat=3) if any(x)})
for b,g,w in [(0,0,[0,27,63,73,15,8,10,37,32,39,87,97]),(0,1,[0,27,56,87,8,9,17,36,65,96,32,41]),(1,1,[0,27,59,84,7,10,17,37,66,94,35,42])]:
 pts=[x for i in w for x in orbit(i,b,g)]; assert iscap(pts)
 S=set(pts);excluded=set()
 for x,y in combinations(pts,2):
  excluded.add(canon(plus(x,y)));excluded.add(canon(plus(x,neg(y))))
 A=[x for x in H if x not in excluded];caps=[C for C in combinations(A,4) if iscap(C)]
 print(b,g,'remaining infinity',len(A),'quadrangles',len(caps),'points',A)
 if caps:assert iscap(pts+list(caps[0]));print('full cap',caps[0])
