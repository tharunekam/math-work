from collections import defaultdict
from math import isqrt
import json,sys
sys.set_int_max_str_digits(0)
def packed_diff(z):
    s=str(z)
    return int(''.join(chr(48+abs(ord(a)-ord(b))) for a,b in zip(s,s[1:])) or '0')
def tri(v):
    r=isqrt(8*v+1)
    return (r-1)//2 if r*r==8*v+1 else None
def run(limit_digits):
    cap=10**limit_digits
    results=[]
    for digit in range(10):
        K=8*digit-9
        seeds=[]
        for y in range(1,isqrt(37*abs(K))+1,2):
            v=10*y*y+K
            if v<1: continue
            x=isqrt(v)
            if x*x!=v or x%2==0:continue
            if 19*x-60*y>0 and 19*y-6*x>0:continue
            seeds.append([x,y])
        hits=[]
        total=0
        for x0,y0 in seeds:
            x,y=x0,y0
            while (y*y-1)//8 <cap:
                a=(y*y-1)//8
                if a>0:
                    total+=1
                    da=packed_diff(a)
                    j=tri(da)
                    if j is not None:
                        z=10*a+digit
                        dc=10*da+abs((a%10)-digit)
                        assert dc == packed_diff(z)
                        jj=tri(dc)
                        hits.append([a,z,j,jj])
                x,y=19*x+60*y,6*x+19*y
        results.append(dict(digit=digit,orbits=seeds,pairs_scanned=total,triangular_parent_and_image=hits))
    return results
if __name__=='__main__':
    print(json.dumps(run(int(sys.argv[1])),indent=2))

