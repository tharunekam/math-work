from math import isqrt
import json,sys

def inverse(k):
    # First digit must be nonzero; padding by copies of this digit is unique.
    def rec(i,d,m,a):
        if i==2*k:
            yield a,m
            return
        step=2 if i<k else 1
        for e in (d-step,d+step):
            if 0<=e<=9:
                yield from rec(i+1,e,10*m+e,a)
    for a in range(1,10):
        yield from rec(0,a,a,a)

def D(m):
    s=str(m)
    return int(''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])) or '0')

def run(K,H):
    out=[]
    for k in range(1,K+1):
        j=2*(10**k-1)//3; target=j*(j+1)//2
        assert str(target)=='2'*k+'1'*k
        place=10**(2*k+1)
        offsets=[place*((10**h-1)//9) for h in range(H+1)]
        count=0; hits=[]
        for a,m in inverse(k):
            count+=1
            for h,off in enumerate(offsets):
                v=a*off+m
                disc=8*v+1;y=isqrt(disc)
                if y*y==disc:
                    assert D(v)==target and (y-1)//2*((y+1)//2)//2==v
                    hits.append({'h':h,'m':str(v),'n':str((y-1)//2),'D':str(target),'j':str(j)})
        out.append({'k':k,'active_words':count,'lengths':[2*k+1,2*k+1+H],'square_tests':count*(H+1),'hits':hits})
    print(json.dumps({'scope':{'K':K,'H':H},'rows':out,'total_tests':sum(x['square_tests'] for x in out)},indent=2))
if __name__=='__main__': run(int(sys.argv[1]),int(sys.argv[2]))
