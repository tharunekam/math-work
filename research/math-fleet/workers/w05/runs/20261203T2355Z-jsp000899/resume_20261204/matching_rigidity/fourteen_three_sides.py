"""Exact interval exclusion for one or two exceptional side pairs."""
from itertools import combinations,product
from fourteen_two_sides import ZERO,ONE,TWO,SCALE,CZ,UNIT,add,sub,mul,div,half,sq,sqrt_iv,ca,cs,cm,cpow,neg

def data(t):
    # t=tan(beta/2). Store unit complex angle factors, not approximated angles.
    den=add(ONE,sq(t))
    cos_beta=div(sub(ONE,sq(t)),den)
    sin_hb=div(t,sqrt_iv(den))
    hb=(sqrt_iv(sub(ONE,sq(sin_hb))),sin_hb)
    sin_hg=mul(mul(TWO,sin_hb),cos_beta)
    hg=(sqrt_iv(sub(ONE,sq(sin_hg))),sin_hg)
    angle_b=cm(hb,hb); angle_g=cm(hg,hg)
    angle_a=cm(cpow(hb,3),(hg[0],neg(hg[1])))
    # Half of exceptional turn (alpha+gamma) = (3 beta+gamma)/4.
    exc=cm(cpow(hb,3),hg)
    halfexc=(sqrt_iv(half(add(ONE,exc[0]))),sqrt_iv(half(sub(ONE,exc[0]))))
    return angle_a,angle_b,angle_g,halfexc

def sign(e,t):
    _,b,_,h=data(t)
    return cm(cpow(b,7-e),cpow(h,e))[0]
def main():
 for e in (1,2):
    lo=0;hi=SCALE//6
    # Avoid zero sqrt arguments influenced by upward rounding at the endpoints.
    lo=SCALE//10000
    assert sign(e,(lo,lo))[0]>0 and sign(e,(hi,hi))[1]<0
    for _ in range(55):
        m=(lo+hi)//2
        c=sign(e,(m,m))
        if c[0]>0:lo=m
        else:
            assert c[1]<0
            hi=m
    a,b,g,_=data((lo,hi))
    typ=[(cm(b,b),[cs(UNIT,b)]),(cm(a,g),[cs(UNIT,a),cs(UNIT,g)])]
    count=close=0;minl=100
    for marked in combinations(range(7),e):
        w=[int(i in marked) for i in range(7)]
        for ds in product(*(typ[v][1] for v in w)):
            count+=1
            p=CZ;u=UNIT;sites=[]
            for v,d in zip(w,ds):
                sites.extend((p,ca(p,u)))
                p=ca(p,cm(u,d));u=cm(u,typ[v][0])
            if not p[0][0]<=SCALE<=p[0][1] or not p[1][0]<=0<=p[1][1]:continue
            close+=1
            intervals=[]
            for p,q in combinations(sites,2):
                x,y=cs(p,q);intervals.append(add(sq(x),sq(y)))
            j=0;prev=0
            for l,h in sorted(intervals,key=lambda t:t[1]):
                if l>prev:j+=1;prev=h
            minl=min(minl,j)
            assert j>=9,(e,w,j)
    print(e,count,close,minl if close else '-')
if __name__=='__main__':main()
