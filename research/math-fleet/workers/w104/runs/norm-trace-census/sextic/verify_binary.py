"""Replay binary-polynomial certificates independently of the Kummer construction."""
import json,math,sys
from pathlib import Path

def reduce_poly(x,m):
    while x and x.bit_length()>=m.bit_length():
        x^=m<<(x.bit_length()-m.bit_length())
    return x
def gcd_poly(x,y):
    while y:x,y=y,reduce_poly(x,y)
    return x
def modpow(x,e,m):
    def multiply(x,y):
        r=0
        while y:
            if y&1:r^=x
            x<<=1;y>>=1
        return reduce_poly(r,m)
    r=1
    while e:
        if e&1:r=multiply(r,x)
        x=multiply(x,x);e>>=1
    return r
def verify(packet):
    n=packet['dimension']; m=int(packet['modulus_hex'],0);q=1<<(n//2)
    assert m.bit_length()==n+1 and modpow(2,1<<n,m)==2
    for p in range(2,n+1):
        if n%p==0 and all(p%t for t in range(2,math.isqrt(p)+1)):
            assert gcd_poly(m,modpow(2,1<<(n//p),m)^2)==1
    size=packet.get('fibre_size',6);assert size in (6,8)
    out=[]
    for j,row in enumerate(packet['rows']):
        d=int(row['exponent']); y=int(row['output_hex'],0);xs=[int(a,0) for a in row['inputs_hex']]
        assert 0<d<q*q-1 and d%(q+1)==1 and d%(q-1)==(-(1<<((j+1)*n//6)))%(q-1)
        assert len(xs)==len(set(xs))==size and all(0<=x<q*q and (x^1) in xs for x in xs)
        assert all(modpow(x,d,m)^modpow(x^1,d,m)==y for x in xs)
        out.append(d)
    assert len(out)==2 and out[0]*out[1]%(q*q-1)==1
    return {'dimension':n,'irreducible':True,'direct_exponents':len(out),'verified_original_inputs':2*size}
if __name__=='__main__':
    for filename in sys.argv[1:]:print(json.dumps(verify(json.loads(Path(filename).read_text()))))
