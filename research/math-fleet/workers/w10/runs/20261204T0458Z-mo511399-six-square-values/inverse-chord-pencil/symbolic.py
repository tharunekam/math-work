from sympy import Matrix,Symbol,Rational,expand,factor,cancel,Poly
h=Symbol('h')
def forms(pairs):
    S=[x+y for x,y in pairs];P=[x*y for x,y in pairs]
    H=Matrix([[p,s,1] for p,s in zip(P,S)])
    if not H.det():return None
    mu,nu,K=map(expand,H.inv()*Matrix([(p-h*s)**2 for p,s in zip(P,S)]))
    L=expand(nu+h*mu);M=expand(K+mu*mu/4)
    Delta=expand(nu**2+4*h*h*K)
    A,B,C,k2=[cancel(f/Delta) for f in (2*mu*L-8*h*M,4*(M-h*L),4*L,L*L)]
    return dict(det=H.det(),mu=mu,nu=nu,K=K,L=L,M=M,Delta=Delta,A=A,B=B,C=C,k2=k2)
if __name__=='__main__':
    for t in [17,16,18,25,89]:
        p=[(8,89),(4,17),(t,4870844)]
        f=forms(p)
        print(t,'det',f['det'],'D',factor(f['Delta']),'C',factor(f['C']))
        if t==17:print('control',[f[n].subs(h,Rational(779,46)) for n in ['A','B','C','k2']])
