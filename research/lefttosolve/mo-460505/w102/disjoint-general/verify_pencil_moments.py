import sympy as S
k,n,t,e,b,h,X,R=S.symbols('k n t e b h X R')
s=n+1;m=(k-1)*n+k;r=1+n*t
E=t*r/s-m*s/k-m*(t-s)
assert S.cancel(E.subs(t,s)-n*(s-k)/k)==0
assert S.expand((r-m)-(s*(n-k+1)+n*(t-s)))==0
poly=n**3-(k-1)**2*(k-2)*n**2-(k**3-3*k**2+4*k-1)*n-k*(k-1)**2
assert S.cancel(k*s*(E.subs(t,n+k)-n)-poly)==0
assert S.expand(k**3-3*k**2+4*k-1-(k*(k-1)*(k-2)+2*k-1))==0
assert S.expand((e-b)*(e-b-h)-(e*(e-1)-(2*b+h-1)*e+b*(b+h)))==0
F=lambda b:(2*b+h-1)*X-b*(b+h)*R
assert S.expand(F(b+h)-F(b)-2*h*(X-(b+h)*R))==0
print('Six polynomial identities: PASS; SymPy',S.__version__)
# Independent necessary arithmetic audit on a finite demonstration box.
# Not an exhaustive parameter classification; no assumptions on geometry.
base=uniform=first=second=0
examples=[None,None,None]
for k in range(3,31):
    for n in range(k+1,101):
        s=n+1;m=(k-1)*n+k
        if m*s%k:continue
        for t in range(s,2*m+1):
            v=k+(m-k)*t;r=1+n*t
            if v*r%k or t*r%s:continue
            p=t*r//s
            if v*p%m:continue
            E=p-m*s//k-m*(t-s)
            if E<=0 or (v-m)*E%m:continue
            base+=1
            if E<min(n+2,2*k-1):
                uniform+=1
                if examples[0] is None:examples[0]=(k,n,t,E)
                continue
            h=k-1;a=(t-m)%h;R=r-m
            if E<1+s*((a or h)-1) or E*s<a*R:
                first+=1
                if examples[1] is None:examples[1]=(k,n,t,E)
                continue
            b=a+h*((E*s-a*R)//(h*R))
            rhs=lambda z:(2*z+h-1)*E*s-z*(z+h)*R
            assert b*R<=E*s<(b+h)*R
            assert rhs(b)>=max(rhs(b-h),rhs(b+h))
            if E*(E-1)<rhs(b):
                second+=1
                if examples[2] is None:examples[2]=(k,n,t,E)
print('demonstration box: 3<=k<=30, k+1<=n<=100, n+1<=t<=2m')
print('positive elementary integral candidates:',base)
print('successive exclusions: uniform, residue, lattice:',uniform,first,second)
print('first examples:',examples)
