"""Verify a single large H(n,k) is invertible modulo p, without polynomial division."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

def trim(a):
    while a and not a[-1]: a.pop()
    return a

def verify(path):
    blob=path.read_bytes()
    raw=gzip.decompress(blob) if path.name.endswith('.gz') else blob
    header,*polys=raw.decode('ascii').splitlines()
    n,k,p=map(int,header.split())
    assert p in (5,7) and len(polys)==4 and 0<n<=2**22 and k>=0
    u,v,r,s=[list(map(int,seq)) for seq in polys]
    assert all(0<=a<p for f in (u,v,r,s) for a in f)
    assert all(len(f)<=n+2 and (not f or f[-1]) for f in (u,v,r,s))
    width=max(1,(2*(p-1).bit_length()+(2*n+2).bit_length()+7)//8)
    def mul(a,b):
        if not a or not b:return []
        def pack(f):return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in f),'little')
        raw=(pack(a)*pack(b)).to_bytes(width*(len(a)+len(b)-1),'little')
        return [int.from_bytes(raw[i:i+width],'little')%p for i in range(0,len(raw),width)]
    def sub(a,b):
        a=a+[0]*max(0,len(b)-len(a))
        for i,vv in enumerate(b):a[i]=(a[i]-vv)%p
        return trim(a)
    det=sub(mul(u,s),mul(v,r))
    assert len(det)==1 and det[0] in (1,p-1)
    # Independent word generation via dyadic tiles, without the MSB C++ word decoder.
    blocks=[[1],[2],[3],[4]]
    tile=1
    while tile<2*n:
        left,right,third,last=blocks
        blocks=[left+right,right+third,left+last,third+right]
        tile*=2
    def tile_letter(a):
        digits=[]
        while a:digits.append(a%2);a//=2
        v=1
        for digit in reversed(digits):v=((1,2),(2,3),(1,4),(3,2))[v-1][digit]
        return v
    j,t=divmod(k,tile)
    samples=(blocks[tile_letter(j)-1]+blocks[tile_letter(j+1)-1])[t:t+2*n]
    a=list(reversed([v%p for v in samples]))
    # Normalize signs to compute U*x^(2n)+V*A.
    total=sub(mul(v,a),[0]*(2*n)+[(-c)%p for c in u])
    assert len(total)-1==n and len(v)-1<n
    return {'order':n,'shift':k,'modulus':p,'unimodular_constant':det[0],
        'degree_first_inverse_denominator':len(v)-1,'degree_exact_residual':len(total)-1,
        'integer_determinant_nonzero':True,'certificate_sha256':hashlib.sha256(blob).hexdigest()}

if __name__=='__main__':print(json.dumps(verify(Path(sys.argv[1]))))
