"""Exact two-point chord and tangent shell on every positive Pell-lift triple."""
import math,itertools,json
from join import pair_lifts

def ordinate(Fs,z):
    n=math.prod(1+c*z for c in Fs);y=math.isqrt(n)
    assert y*y==n
    return y
def candidates(abc,marks):
    a,b,c=abc;A=a+b+c;B=a*b+b*c+c*a;C=a*b*c
    base=[(p,ordinate(abc,p)) for p in [0]+list(marks)]
    branches=[(d,e,f,(d-e)*(d-f)) for d,e,f in [(a,b,c),(b,a,c),(c,a,b)]]
    seen=set();hits={}
    def save(m,n,lab):
        q,rem=divmod(m,n)
        if rem==0 and q>0 and q not in marks and q not in seen:
            hits[q]=(lab,ordinate(abc,q));seen.add(q)
    def translate(m,n,lab):
        if n==0:return
        save(m,n,lab)
        for d,e,f,V in branches:
            U=e*f*(n+d*m)
            if U:save(V*n-U,d*U,lab+'+T'+str(d))
    for x,y in base:
        translate(x,1,str(x))
        slope=A+2*B*x+3*C*x*x;P=4*y*y
        translate(slope*slope-(B+2*C*x)*P,C*P,'2P'+str(x))
    for (x,y),(z,t) in itertools.combinations(base,2):
        s=(x-z)**2
        for sign in [1,-1]:
            translate((y-sign*t)**2-(B+C*(x+z))*s,C*s,'P'+str(x)+('+' if sign==1 else '-')+'P'+str(z))
    return hits
def main():
    rows=[]
    for abc,X,zs in [([3,38,245],40,[3,458]),([1,11,50],48,[7,34])]:
        for z in zs:
            pools=[pair_lifts(X,z,c,10**100)[0] for c in abc]
            found=[];total=0
            for model in itertools.product(*pools):
                if len(set(model))!=3:continue
                total+=1; extra=candidates(model,(X,z))
                if extra:found.append({'abc':sorted(model),'marks_with_ordinates':{str(x):ordinate(model,x) for x in [X,z]+list(extra)},'new':extra})
            rows.append({'source':abc,'anchors':[X,z],'total':total,'models_with_new_marks':found})
    print(json.dumps(rows,indent=2))
if __name__=='__main__': main()
