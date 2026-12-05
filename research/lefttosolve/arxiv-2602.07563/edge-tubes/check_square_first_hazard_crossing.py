"""Seeded checks of the first-gap proof, including x=k and r>k.

Run beside check_square_mesoscopic_linear_tube.py using Python 3.
"""
import math
import random

from check_square_mesoscopic_linear_tube import clog1p, finite_integrals, one_minus_exp


def integrals(sigma, w):
    if abs(sigma*w) < .1:
        g = sum((-sigma)**j * w**(j+1)/(math.factorial(j)*(j+1)) for j in range(16))
        G = sum((-sigma)**j * w**(j+2)/(math.factorial(j)*(j+2)) for j in range(16))
        return g, G
    e=math.exp(-sigma*w)
    return -math.expm1(-sigma*w)/sigma, (1-(1+sigma*w)*e)/sigma**2


def check(k,n,ratio,tilt,w,rng):
    x=k*ratio
    h=tilt/math.sqrt(n)
    t=x*(1+1j*h)
    r=x*(1+h*h)
    sigma=k/(k-1)*(k/x-1)
    gamma=k*k/((k-1)*x)
    e=math.exp(-sigma*w)
    g,G=integrals(sigma,w)
    arrivals=[k*w]+[rng.expovariate(1) for _ in range(k-2)]
    d=[(k-i)*x/(k*i-x) for i in range(2,n+1)]
    beta=[x/(k*i-x) for i in range(2,n+1)]
    a=[1+bi for bi in beta]
    v=[ei/di for ei,di in zip(arrivals[1:],d)]
    theta=[1j*h*ai/(1-1j*h*bi) for ai,bi in zip(a,beta)]
    st=sigma-1j*gamma*h/(1+1j*h)
    et=math.e**(-st*w)
    gt=one_minus_exp(st*w)/st
    survive,q=[],[]
    last=1.
    for vi in v:
        q.append(last*(-math.expm1(-vi)))
        last*=math.exp(-vi)
        survive.append(last)
    b=[0.]+[sum(d[i]*q[i]/k for i in range(j+1)) for j in range(n-1)]
    ba=[0.]+[sum(a[i]*d[i]*q[i]/k for i in range(j+1)) for j in range(n-1)]
    db=[0j]+[sum(theta[i]*d[i]*q[i]/k for i in range(j+1)) for j in range(n-1)]
    weights=[1]*(n-1)+[k-n]
    L=[1+g+e*bj for bj in b]
    Lw=[e*(1-sigma*bj) for bj in b]
    H=[G+w*e*bj for bj in b]
    Hw=[w*e+(1-sigma*w)*e*bj for bj in b]
    phase=[e*baj+gamma*Hj for baj,Hj in zip(ba,H)]
    phasew=[-sigma*e*baj+gamma*Hwj for baj,Hwj in zip(ba,Hw)]
    U=k*w+sum(di*vi for di,vi in zip(d,v))-sum(ww*math.log(lj) for ww,lj in zip(weights,L))
    V=sum(ai*di*vi for ai,di,vi in zip(a,d,v))-sum(ww*pj/lj for ww,pj,lj in zip(weights,phase,L))
    Ug=[k-sum(ww*ljw/lj for ww,ljw,lj in zip(weights,Lw,L))]
    Vg=[-sum(ww*(pjw/lj-pj*ljw/lj**2) for ww,pjw,lj,pj,ljw in zip(weights,phasew,L,phase,Lw))]
    for i in range(n-1):
        indexes=range(i+1,n)
        D=[d[i]/k*survive[i]-(b[j]-b[i+1]) for j in indexes]
        Da=[a[i]*d[i]/k*survive[i]-(ba[j]-ba[i+1]) for j in indexes]
        Ug.append(d[i]-sum(weights[j]*e*dj/L[j] for j,dj in zip(indexes,D)))
        Vg.append(a[i]*d[i]-sum(weights[j]*((e*daj+gamma*w*e*dj)/L[j]
                  -phase[j]*e*dj/L[j]**2) for j,dj,daj in zip(indexes,D,Da)))
    R=sum(vi*Ui for vi,Ui in zip([w]+v,Ug))
    change=-sum(th*di*vi for th,di,vi in zip(theta,d,v))+sum(
        ww*clog1p((gt-g+(et-e)*bj+et*dbj)/lj) for ww,bj,dbj,lj in zip(weights,b,db,L))
    assert min(Ug)>0 and 0<R<=2*U+1e-8
    grad=max(abs(Vi)/Ui for Vi,Ui in zip(Vg,Ug))
    remainder=abs(change+1j*h*V)/(h*h*R)
    js=finite_integrals(k,t,arrivals)
    jr=finite_integrals(k,r,arrivals)
    full=math.prod(1+j/k for j in js)
    trunc=math.prod(1+js[min(i,n-1)]/k for i in range(k-1))
    real=math.prod(1+j.real/k for j in jr)
    tail=math.exp(.02)*3*r/n*math.exp(-sum(i*arrivals[i-1] for i in range(2,n+1))/(3*r))
    transfer=abs(full-trunc)/(tail*real)
    assert transfer<=1.000001
    # Loose absolute bounds suffice as implementation sanity checks.
    assert grad<25 and remainder<25
    return R/U,grad,remainder,transfer


def main():
    rng=random.Random(260207564)
    rows=[check(k,n,ratio,tilt,w,rng) for k in (40,80,140) for n in (4,9,16)
          for ratio in (.5,.75,.98,.999,1.) for tilt in (-.09,.09)
          for w in (.00001,.01,.2,.7,1.) for _ in range(2)]
    print(f'{len(rows)} cases, including x=k and r>k')
    for name, value in zip(('R/U','gradient/U_i','|W|/(h^2 R)','physical transfer ratio'),map(max,zip(*rows))):
        print(f'{name}: {value:.8g}')


if __name__=='__main__':
    main()
