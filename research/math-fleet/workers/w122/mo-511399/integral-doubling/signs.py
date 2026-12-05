import sympy as sp
a,b,c,x,A,B,C,X=sp.symbols('a b c x A B C X')
K=a*b*c;H=a*b+a*c+b*c;J=a+b+c
F=K*x**3+H*x**2+J*x+1
N=K**2*x**4-2*K*J*x*x-8*K*x+J**2-4*H
T=K*F
positive={
 'input_strict':(x*T-N,{a:A+1,b:B+1,c:C+1,x:X+1}),
 'two_gap':(N-(x-2)*T,{a:1+A,b:2+A+B,c:3+A+B+C,x:X+1}),
 'a_at_least_three':(N-(x-1)*T,{a:3+A,b:4+A+B,c:5+A+B+C,x:X+5}),
 'b_at_least_four':(N-(x-1)*T,{a:2,b:4+B,c:5+B+C,x:X+5}),
 'c_at_least_six':(N-(x-1)*T,{a:2,b:3,c:6+C,x:X+5}),
 'b_too_large':(N-(x-1)*T,{a:1,b:5*(X+5)+B,c:5*(X+5)+B+C,x:X+5}),
 'exception_four':((x-1)*T-N,{a:2,b:3,c:4,x:X+5}),
 'exception_five':((x-1)*T-N,{a:2,b:3,c:5,x:X+5}),
}
for label,(f,ss) in positive.items():
 z=sp.Poly(f.subs(ss,simultaneous=True),A,B,C,X)
 coeff=z.coeffs()
 print(label,'terms',len(coeff),'min',min(coeff),'max',max(coeff),'const',z.TC())
