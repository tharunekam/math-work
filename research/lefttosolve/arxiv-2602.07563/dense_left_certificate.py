"""Outward-rounded enclosure for the complex fixed-cutoff empirical bridge.

Requires Python 3 and NumPy (IEEE binary64, basic operations and sqrt).
Checks the closed rectangle -2<=Re v<=0, 0<=Im v<=2 intersected with |v|<=2.
"""
import numpy as np

N = 128
P = 64
dx = 0.5 / N
lo = lambda t: np.nextafter(t, -np.inf)
hi = lambda t: np.nextafter(t, np.inf)

class R:
    def __init__(self, l, h=None):
        self.l, self.h = np.asarray(l), np.asarray(l if h is None else h)
    def __add__(self, b):
        b=real(b)
        return R(lo(self.l+b.l),hi(self.h+b.h))
    __radd__=__add__
    def __neg__(self): return R(-self.h,-self.l)
    def __sub__(self,b): return self + (-real(b))
    def __rsub__(self,b): return real(b) + (-self)
    def __mul__(self,b):
        b=real(b)
        p=[self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h]
        return R(lo(np.minimum.reduce(np.broadcast_arrays(*p))),hi(np.maximum.reduce(np.broadcast_arrays(*p))))
    __rmul__=__mul__
    def inv(self):
        assert np.all(self.l>0)
        return R(lo(1/self.h),hi(1/self.l))
    def __truediv__(self,b): return self*real(b).inv()
    def __rtruediv__(self,b): return real(b)*self.inv()
    def sq(self):
        a=np.maximum(np.maximum(self.l,-self.h),0)
        b=np.maximum(-self.l,self.h)
        return R(np.maximum(0,lo(a*a)),hi(b*b))
    def absmax(self): return np.maximum(-self.l,self.h)
    def cap(self,b): return R(np.maximum(self.l,b.l),np.minimum(self.h,b.h))
    def av(self, rev=False):
        # Average of an enclosed function on [0,x] for x anywhere in a cell.
        l=self.l[...,::-1] if rev else self.l; h=self.h[...,::-1] if rev else self.h
        # Equal cell widths. Normal cumsum has relative coefficient error <=
        # N*u/(1-N*u), including signed sums via the absolute sum bound.
        n=np.arange(1,N+1)
        err=hi(1e-290+hi(2**-43 * np.max(np.maximum(-l,h),axis=-1,keepdims=True)))
        sl=lo(lo(np.cumsum(l,axis=-1)/n)-err); sh=hi(hi(np.cumsum(h,axis=-1)/n)+err)
        a=np.minimum(sl,np.concatenate([l[...,:1],sl[...,:-1]],axis=-1))
        b=np.maximum(sh,np.concatenate([h[...,:1],sh[...,:-1]],axis=-1))
        return R(a[...,::-1],b[...,::-1]) if rev else R(a,b)

def real(t): return t if isinstance(t,R) else R(t)

class C:
    def __init__(self,r,i=0):
        self.r=real(r); self.i=real(i)
    def __add__(self,b):
        b=comp(b); return C(self.r+b.r,self.i+b.i)
    __radd__=__add__
    def __neg__(self): return C(-self.r,-self.i)
    def __sub__(self,b): return self+(-comp(b))
    def __rsub__(self,b): return comp(b)+(-self)
    def __mul__(self,b):
        if not isinstance(b,C): return C(self.r*b,self.i*b)
        return C(self.r*b.r-self.i*b.i,self.r*b.i+self.i*b.r)
    __rmul__=__mul__
    def inv(self):
        q=(self.r.sq()+self.i.sq()).inv()
        return C(self.r*q,(-self.i)*q)
    def __truediv__(self,b): return self*comp(b).inv()
    def __rtruediv__(self,b): return self.inv()*comp(b)
    def av(self,rev=False): return C(self.r.av(rev),self.i.av(rev))
    def cap(self,b): return C(self.r.cap(b.r),self.i.cap(b.i))
    def absmax(self): return hi(np.sqrt((self.r.sq()+self.i.sq()).h))

def comp(t): return t if isinstance(t,C) else C(t)

def calculate(col):
    # Powers-of-two N and P keep the partition endpoints exact.
    assert N & (N-1)==0 and P & (P-1)==0
    j=np.arange(P)
    good=col*col+j*j<=P*P
    j=j[good,None]
    v=C(R(-2*(col+1)/P,-2*col/P),R(2*j/P,2*(j+1)/P))
    x=R(np.arange(N)*dx,(np.arange(N)+1)*dx); s=.5-x; X=1-x; a=.5+x; w=x*s
    F=(1/a).av(True); G=(1/X).av()
    f0=F*s; M=v/(1-v*(f0/X))
    vn=0.5*(v.r.l+v.r.h)+.5j*(v.i.l+v.i.h)
    xn=(x.l+x.h)/2; sn=.5-xn; Xn=1-xn; an=.5+xn
    fn=-np.log(an); gn=-np.log(Xn); hn=0*xn
    for _ in range(24):
        h=hn*xn*sn; un=h/(an*(an+h)); zn=h/Xn**2
        un=(np.cumsum(un[...,::-1],axis=-1)[...,::-1]-.5*un)*dx
        zn=(np.cumsum(zn,axis=-1)-.5*zn)*dx
        hn=(vn/(1-vn*fn/Xn)*(fn*(gn-zn)-un*(gn+h/Xn-zn)))/(xn*sn)
    center=C(hn.real,hn.imag)
    def evaluate(q):
        h=q*w; Y=h+a; U=(h/(Y*a)).av(True); V=(h*X.inv().sq()).av()
        g=q*(s/X)+G-V
        return M*((-V+G)*F-U*g)
    err=(evaluate(center)-center).absmax()
    rad=.375
    assert np.max(hi(center.absmax()+rad))<4
    hbar=C(R(lo(hn.real-rad),hi(hn.real+rad)),R(lo(hn.imag-rad),hi(hn.imag+rad)))
    h=hbar*w; Y=h+a; Uy=(1/Y).absmax()
    U=(h/(Y*a)).av(True); V=(h*X.inv().sq()).av()
    Vb=(w*X.inv().sq()).av()
    U1=(w*R(0,Uy).sq()).av(True)
    lip=R(0,M.absmax())*(F*Vb+U1*R(0,(hbar*(s/X)+G-V).absmax())
                        +R(0,U.absmax())*(s/X+Vb))
    lhs=hi(err+hi(rad*lip.h))
    if np.max(lhs)>=rad:
        idx=np.unravel_index(lhs.argmax(),lhs.shape);print("ball",col,idx,err[idx],lip.h[idx],lhs[idx],flush=True)
        raise RuntimeError("local ball did not close")
    h=hbar*w; Y=h+a; U=(h/(Y*a)).av(True); V=(h*X.inv().sq()).av()
    f=(-U+F)*s; g=(hbar*(s/X)+G-V)*x
    E=comp(X)-v*f; D=Y-v*g
    tp=hi((1/Y).absmax()*(1/E).absmax())
    yp_over_Y2=hi(hi(hi((D/Y).absmax()*tp)*X.h)*(1/Y).absmax())
    gp=hi((D/Y).absmax()*(1/E).absmax())
    # Positive cumulative integrals: at most N products/adds/divisions,
    # so multiplying by 1+2^-43 is a rounding upper enclosure.
    inflate=1+2**-43
    def prevsum(z): return hi(1e-290+hi(np.cumsum(z,axis=-1)*dx*inflate))
    def tot(z): return prevsum(z)[...,-1]
    tail=prevsum(yp_over_Y2[...,::-1])[...,::-1]
    drift=tot(hi(tp*hi((D/Y).absmax()+hi((v*g).absmax()*tail))))
    ll=prevsum(tp); length=ll[...,-1]
    # For t>=0 with t<=1 we use exp(t)<=1/(1-t/2)^2 for t<2.
    extra=np.zeros_like(length)
    for i in range(N):
        # Compute suffix sums directly (subtracting upper bounds is unsound).
        span=hi(prevsum(tp[...,:i+1][...,::-1])[...,::-1]/2)
        bfac=hi(1/lo(lo(1-span/2)**2))
        assert np.all(span<1)
        b1=hi((v/Y).absmax()[...,i]*tot(hi(hi(gp[...,:i+1]*span)*bfac)))
        b2=hi((v/Y).absmax()[...,i]*tot(hi(hi(hi(gp[...,:i+1]*span)*span)*bfac)))
        extra=np.maximum(extra,hi(hi(b1*b1)+b2))
    return float(np.max(length)), float(np.max(hi(drift+extra)/2))
if __name__=='__main__':
    nmax=cmax=0
    for col in range(P):
        length,c=calculate(col)
        nmax=max(nmax,length);cmax=max(cmax,c)
        print(col, length,c,flush=True)
    print("Maximum path length and Gaussian exponent",nmax,cmax)
    assert cmax<2
