import sympy as s
h=s.symbols('h');k=s.Rational(1,2);w=(k**6-1)/(3*h);A=(h+w)/2;B=(h-w)/(2*k);a,b,c,d=[s.factor(z) for z in (A-1,B-k*k,A+1,B+k*k)];m=s.factor((b+c)/(a+d));t=s.factor(b-m*a);g=s.factor(-3*m*m*t/(m**3-1)-a+d);i=s.factor(m*g+t);e=s.factor(c*(2*a**3-c**3)/(a**3+c**3));f=s.factor(a*(2*c**3-a**3)/(a**3+c**3))
for name in ['a','b','c','d','m','t','g','i','e','f']:
 z=globals()[name];print(name,z,'at20',z.subs(h,20),float(z.subs(h,20)))
print('cuberel',s.factor(c**3-a**3-(f**3-e**3)),s.factor(b**3-a**3-(i**3-g**3)),s.factor(c**3-a**3-(d**3-b**3)))
