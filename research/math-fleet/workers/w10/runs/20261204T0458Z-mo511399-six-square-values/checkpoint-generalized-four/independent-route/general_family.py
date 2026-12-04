"""Enumerate the bi-parametric regular-family secant construction with exact integer arithmetic."""
import argparse,math,sys

def family(P,Q,steps):
    seen=set(); curves=0;modular_candidates=0;good=0
    for p in range(1,P+1):
        for q in range(1,Q+1):
            if p==q or math.gcd(p,q)>1:continue
            d=p-q;M=(p+q)**2;coef=d*d
            g=math.gcd(coef,M);rhs=-4*d
            if rhs%g:continue
            period=M//g
            k0=(rhs//g)*pow(coef//g,-1,period)%period
            curves+=1
            A=p**3+p*p*q-p*q*q
            B=2*p**3-2*p*p*q+4*p*q*q-2*q**3
            C=p**3-2*p*p*q+3*p*q*q-q**3
            L=p**3+2*p*p*q-p*q*q
            N=p**3-p*p*q+3*p*q*q-q**3
            den=q*d*d
            for z in range(steps):
                k=k0+period*z;u=q*k-1
                if u<=0:continue
                t=(coef*u-4*q*q)//M
                if t<=0:continue
                discr=q*((A*t+B)*t+C);modular_candidates+=1
                if discr<=0:continue
                s=math.isqrt(discr)
                if s*s!=discr:continue
                good+=1
                r0,r1=L*t+N-2*p*s,L*t+N+2*p*s
                if min(r0,r1)<=0 or r0%den or r1%den:continue
                b=p*k+1;c=b*(t+1)+1
                xs=sorted({t,u,r0//den,r1//den})
                if len(xs)!=4 or (b,c) in seen:continue
                assert all((v:=(x+1)*(b*x+1)*(c*x+1))==math.isqrt(v)**2 for x in xs)
                seen.add((b,c))
                print(1,b,c,4,*xs,sep='\t',flush=True)
    print(f'ratios={curves}, positive instances={modular_candidates}, square discriminants={good}, distinct four curves={len(seen)}',file=sys.stderr)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('max_numerator',type=int);ap.add_argument('max_denominator',type=int);ap.add_argument('residue_steps',type=int);ns=ap.parse_args();family(ns.max_numerator,ns.max_denominator,ns.residue_steps)
