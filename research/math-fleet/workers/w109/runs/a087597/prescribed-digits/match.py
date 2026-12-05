"""Construct actual triangular inputs with prescribed high and low output digits."""
from math import isqrt

def tri(n):
    return n * (n+1) // 2

def differences(m):
    w = str(m)
    return ''.join(str(abs(int(a)-int(b))) for a,b in zip(w,w[1:])).lstrip('0') or '0'

def walk(start, steps):
    out=[start]
    for d in steps:
        assert 0<=d<=5
        x=out[-1]
        out.append(x+d if x+d<=9 else x-d)
    return out

def first_index_at_least(m):
    n=(isqrt(8*m+1)-1)//2
    return n+(tri(n)<m)

def construct(output, h, ell):
    """The two requested output ends may be independently chosen from digits 0..5."""
    y=str(output)
    L=len(y)+1
    assert h>=1 and ell>=1 and len(y)>=2*(h+ell)+4
    pre=walk(5,map(int,y[:h]))
    # Read backwards from units 0, obtaining a low triangular-input word.
    low=walk(0,map(int,reversed(y[-ell:])))
    residue=0
    power=10
    for a in low[1:]:
        step=(a-tri(residue)//power)%10
        residue+=2*power*step
        power*=10
    modulus=2*power
    prefix=int(''.join(map(str,pre)))
    scale=10**(L-h-1)
    lo=first_index_at_least(prefix*scale)
    at=lo+(residue-lo)%modulus
    value=tri(at)
    assert value<(prefix+1)*scale
    dy=differences(value)
    assert len(dy)==len(y) and dy.startswith(y[:h]) and dy.endswith(y[-ell:])
    return at,value,int(dy)

if __name__=='__main__':
    for k in (11,30,90,240):
        j=2*(10**k-1)//3
        y=tri(j)
        h=(k-2)//2
        ell=k-2-h
        n,m,d=construct(y,h,ell)
        print(k,h,ell,'input-index-digits',len(str(n)),
              'matching-leading',str(d)[:h]==str(y)[:h],
              'matching-trailing',str(d)[-ell:]==str(y)[-ell:],
              'whole-match',d==y)
