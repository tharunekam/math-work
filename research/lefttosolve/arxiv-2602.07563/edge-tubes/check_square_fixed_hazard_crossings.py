"""Pointwise checks for the signed-prefix tube using only Python's standard library.

Exercises real, zero, and negative prefix hazards. Run next to
check_square_mesoscopic_linear_tube.py.
"""
import cmath
import math
import random
from check_square_mesoscopic_linear_tube import finite_integrals


def g_and_elapsed(s, w):
    if abs(s*w)<.1:
        return tuple(sum((-s)**j*w**(j+o)/(math.factorial(j)*(j+o)) for j in range(17))
                     for o in (1,2))
    e=cmath.exp(-s*w)
    return (1-e)/s, (1-e*(1+s*w))/(s*s)


def model(k,x,h,w,v):
    p=len(w)
    n=p+len(v)
    t=x*(1+1j*h)
    sigma=[k/(k-i)*(k*i/x-1) for i in range(1,p+1)]
    gamma=[k*k*i/((k-i)*x) for i in range(1,p+1)]
    survival, real_sum, rate_score=1., 0., 0.
    complex_survival, complex_sum=1+0j, 0j
    sum_gamma=0.
    Z=0.
    idx=range(p+1,n+1)
    d=[(k-i)*x/(k*i-x) for i in idx]
    a=[1+x/(k*i-x) for i in idx]
    delta=[1j*h*ai/(1-1j*h*(ai-1)) for ai in a]
    C=k*sum(w)+sum(di*vi for di,vi in zip(d,v))
    U=C
    V=sum(ai*di*vi for ai,di,vi in zip(a,d,v))
    change=-sum(de*di*vi for de,di,vi in zip(delta,d,v))
    b=ba=0.
    db=0j
    tail=1.
    K_values=[]
    sigwait=[]
    for j in range(n):
        if j<p:
            wi=w[j]
            s=sigma[j]; dy=gamma[j]
            g,G=g_and_elapsed(s,wi)
            g,G=g.real,G.real
            st=s-1j*h*dy/(1+1j*h)
            gt=g_and_elapsed(st,wi)[0]
            rate_score+=survival*(sum_gamma*g+dy*G)
            real_sum+=survival*g
            complex_sum+=complex_survival*gt
            survival*=math.exp(-s*wi)
            complex_survival*=cmath.exp(-st*wi)
            sum_gamma+=dy*wi
            Z+=max(0,-s)*wi
            sigwait.append((s,wi))
        else:
            e=j-p
            q=tail*(-math.expm1(-v[e]))
            tail*=math.exp(-v[e])
            b+=d[e]*q/k
            ba+=a[e]*d[e]*q/k
            db+=delta[e]*d[e]*q/k
        L=1+real_sum+survival*b
        phase=rate_score+survival*(sum_gamma*b+ba)
        lc=1+complex_sum+complex_survival*(b+db)
        mult=1 if j<n-1 else k-n
        U-=mult*math.log(L)
        V-=mult*phase/L
        change+=mult*cmath.log(lc/L)
        # Rebuild the sign-split real remainder independently.
        prev=1.
        lasts=[]
        accum=0.
        for sj,wj in reversed([pair for pair in sigwait if pair[0]<0]):
            accum+=(-sj)*wj
            lasts.append(accum)
        reverse=0.
        for (sj,wj),sm in zip((pair for pair in sigwait if pair[0]<0),reversed(lasts)):
            new=1/(-sj)
            reverse+=(new-prev)*(-math.expm1(-sm))
            prev=new
        positive=0.
        attenuation=1.
        for sj,wj in [pair for pair in sigwait if pair[0]>=0]:
            positive+=attenuation*g_and_elapsed(sj,wj)[0].real
            attenuation*=math.exp(-sj*wj)
        K=1+reverse+positive+attenuation*b
        assert abs(L-math.exp(Z)*K)<1e-9*max(1,L)
        K_values.append(K)
    return U,V,change,K_values


def trial(k,x,tilt,scale,rng):
    p=math.ceil(4*(x/k))+1
    n=p+4
    w=[scale*(.2+.7*rng.random()) for _ in range(p)]
    v=[.003+.10*rng.random() for _ in range(n-p)]
    h=tilt/math.sqrt(n)
    U,V,change,K=model(k,x,h,w,v)
    values=w+v
    gradU=[]; gradV=[]
    for i in range(n):
        delta=min(1e-5,values[i]/4)
        hi=values[:]; lo=values[:]
        hi[i]+=delta;lo[i]-=delta
        uh,vh,*_=model(k,x,h,hi[:p],hi[p:])
        ul,vl,*_=model(k,x,h,lo[:p],lo[p:])
        gradU.append((uh-ul)/(2*delta))
        gradV.append((vh-vl)/(2*delta))
    R=sum(z*g for z,g in zip(values,gradU))
    assert min(gradU)>0 and R<=2*U+2e-6
    assert sum((1-1/t)**2*(1 if j<n-1 else k-n) for j,t in enumerate(K))<=R+1e-6
    rem=abs(change+1j*h*V)/(h*h*R)
    t=x*(1+1j*h);r=x*(1+h*h)
    gaps=[k*z for z in w]+[z*(k-i)*x/(k*i-x) for i,z in enumerate(v,p+1)]
    gaps.extend(rng.expovariate(1) for _ in range(k-n-1))
    jt=finite_integrals(k,t,gaps)
    jr=finite_integrals(k,r,gaps)
    # Normalize each factor by its positive full counterpart before taking products.
    full=math.prod((1+z/k)/(1+zr.real/k) for z,zr in zip(jt,jr))
    trunc=math.prod((1+jt[min(j,n-1)]/k)/(1+jr[j].real/k) for j in range(k-1))
    a=sum(max(0.,-k*(k*i/r-1)/(k-i))*wi for i,wi in enumerate(w,1))
    tail=math.exp(a)*2*r/n*math.exp(-sum(i*gaps[i-1] for i in range(p+1,n+1))/(2*r))
    transfer=abs(full-trunc)/tail
    assert transfer<=1+1e-9
    return R/U,max(abs(g)/u for g,u in zip(gradV,gradU)),rem,transfer


def main():
    rng=random.Random(260207565)
    rows=[trial(k,ratio*k,h,s,rng) for k in (56,96) for ratio in (.75,1.,1.75,2.,2.4,3.,3.5,4.,5.)
          for h in (-.03,.03) for s in (.02,.5,1.)]
    print(f'{len(rows)} cases through x/k=5, including five zero-hazard marks')
    for name,v in zip(('R/U','gradient/U_i','|W|/(h^2 R)','transfer bound ratio'),map(max,zip(*rows))):
        print(f'{name}: {v:.8g}')

if __name__=='__main__':
    main()
