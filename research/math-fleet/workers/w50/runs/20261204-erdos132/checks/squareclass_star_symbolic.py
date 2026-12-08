import sympy as s
A,B,C,x,y,u,v,r,t=s.symbols('A B C x y u v r t')
q=lambda x,y:A*x*x+2*B*x*y+C*y*y
b=lambda x,y,u,v:A*x*u+B*(x*v+y*u)+C*y*v
D,a,c,e=q(x,y),q(u,v),q(r,t),b(u,v,r,t)
p,h=2*b(x,y,u,v),2*b(x,y,r,t)
assert s.expand(a*c-e**2-(A*C-B**2)*(u*t-v*r)**2)==0
assert s.expand(4*D*(a*c-e**2)-p*p*c-h*h*a+2*p*h*e)==0
assert s.expand(q(x+u,y+v)-D-a-p)==0
assert s.expand(q(u-r,v-t)-a-c+2*e)==0
F=a*c*q(u-r,v-t)-4*D*(A*C-B**2)*(u*t-v*r)**2
G=-(p+a)*(c*(p-a)-2*h*e)-(h+c)*(a*(h-c)+2*a*e)
assert s.expand(F-G)==0
print('five exact symbolic polynomial identities verified')
