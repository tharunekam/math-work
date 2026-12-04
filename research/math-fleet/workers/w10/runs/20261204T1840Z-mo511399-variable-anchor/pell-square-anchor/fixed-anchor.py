"""Finite completions of two individually square factors at X by a largest branch c."""
import math,json,itertools
import sympy as s

def finish(X,U,V):
    a,rem=divmod(U*U-1,X);assert rem==0
    b,rem=divmod(V*V-1,X);assert rem==0
    ans={}
    for usign in [1,-1]:
        u=U*usign;Q=u*V
        g=X*(u-V)**2;h=X*(u+V)**2
        for w0 in s.divisors(g):
            w=int(w0)+1
            if h%(w+1): continue
            c,rem=divmod(w*w-1,X)
            if rem or c<a+b or w==Q:continue
            numer=X*(w**4-(3+X*(a+b))*w*w+2*Q*w)
            den=(w*w-1)*(w-Q)**2
            y,rem=divmod(numer,den)
            if rem or y<1 or y==X:continue
            ys=[]
            for x in [y,X]:
                F=(1+a*x)*(1+b*x)*(1+c*x)
                z=math.isqrt(F);assert z*z==F;ys.append(z)
            ans[(w,y)]={'w':w,'y':y,'a':a,'b':b,'c':c,'ordinates':ys,'sign':usign}
    return list(ans.values())

def main():
    for X,roots in [(40,[11,39,99]),(48,[7,23,49])]:
        for u,v in itertools.combinations(roots,2):
            print(json.dumps({'X':X,'u':u,'v':v,'rows':finish(X,u,v)}))
if __name__=='__main__':main()
