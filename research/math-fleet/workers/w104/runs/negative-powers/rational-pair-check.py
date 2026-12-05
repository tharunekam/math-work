"""Check the negative-rational pair polynomial directly in binary fields."""
from math import gcd
from pathlib import Path
import runpy

field = runpy.run_path(str(Path(__file__).with_name('fixed-exponents.py')))


def polynomial_mul(a, b):
    answer = 0
    while b:
        if b & 1:
            answer ^= a
        a, b = a << 1, b >> 1
    return answer


def polynomial_power(a, j):
    out = 1
    for _ in range(j):
        out = polynomial_mul(out, a)
    return out


def dickson_half(j):
    prev, cur = 0, 2
    for _ in range(1, j):
        prev, cur = cur, (cur << 1) ^ prev
    assert cur & 3 == 2
    reduced = 0
    for i in range(1, cur.bit_length()):
        if cur >> i & 1:
            assert i % 2 == 1
            reduced |= 1 << ((i-1)//2)
    return reduced


def field_table(n):
    q=1 << n
    modulus=next(f for f in range(q+1,2*q,2) if field['irreducible'](f,n))
    for generator in range(2,q):
        exp,log=[],[-1]*q
        x=1
        while log[x]<0:
            log[x]=len(exp);exp.append(x);x=field['mul'](x,generator,modulus)
        if len(exp)==q-1:
            assert x==1
            return exp,log
    raise AssertionError('no primitive generator')


def main():
    tests=inputs=triples=0
    for n in range(4,13,2):
        q=1 << n; half=1 << (n//2);exp,log=field_table(n)
        def pw(v,k):
            return exp[log[v]*k%(q-1)] if v else 0
        for a in (1,3,5,7,9,11,13):
            for b in (1,3,5,7,9,11,13):
                if a*b==1 or gcd(a,b)!=1 or gcd(b,q-1)!=1:
                    continue
                h=(a+b)//2; d=(-a*pow(b,-1,q-1))%(q-1) or q-1
                ha,hb=dickson_half(a),dickson_half(b)
                assert field['gcd'](ha,hb)==1
                poly=polynomial_mul(polynomial_power(ha,b),polynomial_power(hb,a))<<h
                assert poly.bit_length()==1+a*b and (poly&-poly)==1<<h
                terms=[k for k in range(poly.bit_length()) if poly>>k&1]
                def at(t):
                    z=0
                    for k in terms:z ^= pw(t,k)
                    return z
                tests+=1
                values={}
                for x in range(2,q):
                    ratio=exp[(log[x^1]-log[x])%(q-1)]
                    w=pw(ratio,pow(b,-1,q-1));t=w ^ pw(w,-1); y=pw(x,d)^pw(x^1,d)
                    z=at(t)
                    assert pw(y,b)==z
                    inputs+=1
                    if z and pw(t,half)==t:
                        values.setdefault(z,{}).setdefault(t,set()).add(x)
                for fibre in values.values():
                    assert all(len(pair)==2 and len({x^1 for x in pair} & pair)==2 for pair in fibre.values())
                    if len(fibre)>=3:
                        points=set().union(*list(fibre.values())[:3]);assert len(points)==6
                        assert len({pw(x,d)^pw(x^1,d) for x in points})==1
                        triples+=1
    print(f'{tests} rational exponent/field combinations, {inputs} ordered non-endpoint inputs, {triples} half-field output values with independently checked six-point fibres.')


if __name__=='__main__':
    main()
