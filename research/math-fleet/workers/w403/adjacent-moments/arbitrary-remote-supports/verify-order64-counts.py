"""Independent exact count sieve for the (65,61) moving orientation."""
from math import prod
from bisect import bisect_left
import json

def run(cap=155808):
    # These products differ from the incremental ratio update in the JS proof.
    p = [prod(range(c+1,c+66)) for c in range(2,cap+1,2)]
    q = [128*prod(range(b+3,b+64)) for b in range(0,2*cap+1,2)]
    blocks = [(1,1)]
    for n in range(256,2*cap+257,256):
        unit=prod(range(n-255,n+1)); l,u=blocks[-1]
        l*=unit;u*=unit
        shift=max(0,u.bit_length()-90)
        blocks.append((l>>shift,(u+(1<<shift)-1)>>shift))
    def fact(n):
        l,u=blocks[n//256];extra=prod(range((n//256)*256+1,n+1))
        return l*extra,u*extra
    def feasible(a,b,c,d):
        base=a.bit_length()-b.bit_length()
        for k in range(base-1,base+2):
            numerator=1<<max(0,k);denominator=1<<max(0,-k)
            if a*denominator<=b*numerator and d*numerator<=c*denominator:return True
        return False
    close=[]; survivors=[]; quadratic=[]
    for i,value in enumerate(p):
        c=2*i+2;C=16*c
        lower=(value*(C-1)+C-1)//C
        b_index=bisect_left(q,lower)
        while b_index<len(q):
            b=2*b_index;B=16*(b+2)
            if b>2*c-1 or q[b_index]*(B-1)>B*value:break
            close.append([c,b])
            if q[b_index]*16*c*c>=value*(16*c*c-130) and q[b_index]*(16*(b+2)**2-122)<=value*16*(b+2)**2:quadratic.append([c,b])
            bl,bu=fact(b+2);cl,cu=fact(c)
            if feasible(bl*(C-1),cu*C*2,bu*B,cl*(B-1)*2):
                survivors.append([c,b])
            b_index+=1
    return dict(cap=cap,close=len(close),survivors=survivors,closePairs=close,quadraticSurvivors=quadratic)
if __name__=='__main__':print(json.dumps(run()))
