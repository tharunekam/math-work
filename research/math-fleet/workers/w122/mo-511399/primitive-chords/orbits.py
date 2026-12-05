from math import gcd,isqrt
import sys


def models(cutoff, square_height):
    for s in range(3,square_height+1):
        for p in range(1,(s-1)//2+1):
            q=s-p
            if gcd(p,q)==1:
                yield 0, (p*p,q*q,s*s)
    for t in range(5,isqrt(cutoff)+2):
        c=(t-1)**2
        if c>cutoff:break
        if min((c-t)**2,t*(t-2)**2)>cutoff:break
        stack=[(1,t,c)]
        while stack:
            a,b,c=stack.pop()
            for old,left,right in ((a,b,c),(b,a,c)):
                d,rem=divmod((right-left)**2,old)
                assert not rem
                if d>c and d<=cutoff:
                    nxt=(left,right,d)
                    assert tuple(sorted(nxt))==nxt and gcd(*nxt)==1
                    assert (sum(nxt))**2-4*(left*right+left*d+right*d)==(t-4)*left*right*d
                    yield t-4,nxt
                    stack.append(nxt)

if __name__=='__main__':
    max_c, max_height=map(int,sys.argv[1:]);seen=set()
    for k,triple in models(max_c,max_height):
        assert triple not in seen
        seen.add(triple)
        print(k,*triple)
