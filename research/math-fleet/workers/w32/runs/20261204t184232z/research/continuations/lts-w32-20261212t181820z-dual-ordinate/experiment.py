from math import gcd, prod
import json

def case(P,Q,M,h):
    D=P*Q
    A=[(x*D,s*k*P*P) for x in range(M) for k in range(1,h+1) for s in [-1,1]]
    B=[(x*D,s*k*Q*Q) for x in range(M) for k in range(1,h+1) for s in [-1,1]]
    C=[(-y,x) for x,y in B]
    assert len(set(A))==len(set(B))==len(set(C))==2*M*h
    assert not set(A)&set(B) and not set(A)&set(C)
    def calc(B):
        values=set(); minpin=len(B); g=0
        for x,y in A:
            pin={(x-u)**2+(y-v)**2 for u,v in B}
            minpin=min(minpin,len(pin)); values.update(pin)
        for d in values:g=gcd(g,d)
        return [len(values),minpin,g]
    overlaps=sum(sum(1 for a in range(1,M) if k*l%a==0 and a<=k*l//a and a+k*l//a<M) for k in range(1,h+1) for l in range(1,h+1))
    built,control=calc(B),calc(C)
    assert built[0]==2*M*h*h-overlaps and built[2]==1
    assert sorted(x*x+y*y for x,y in B)==sorted(x*x+y*y for x,y in C)
    return dict(P=P,Q=Q,M=M,h=h,n=len(A),constructed=built,control=control,overlaps=overlaps,edges=2*len(A)**2)

def main():
    cases=[case(prod(p),prod(q),M,h) for p,q in [([5,101],[13,109]),([5,1009],[17,1013]),([5,101,10009],[13,109,10037])] for M,h in [(4,2),(8,3),(16,4),(24,6),(32,8)]]
    print(json.dumps(cases,separators=(',',':')))
if __name__=='__main__':main()
