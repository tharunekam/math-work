"""Construct the depth-two primitive certificate from small inert congruences."""
import json
from math import gcd, isqrt, prod
from pathlib import Path

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))

def crt(parts):
    modulus = prod(m for _, m in parts)
    value = sum(a * (modulus // m) * pow(modulus // m, -1, m) for a, m in parts)
    return value % modulus, modulus

def local_norm(value, p):
    modulus = p * p
    roots = {a*a % p: a for a in range(p)}
    for a in range(p):
        b = roots.get((value-a*a) % p)
        if b is None:
            continue
        if not a:
            a,b = b,a
        if not a:
            continue
        t = ((value - a*a - b*b) // p) * pow(2*a,-1,p) % p
        x,y = a+p*t,b
        assert (x*x+y*y-value) % modulus == 0
        return x,y
    raise ValueError((value,p))

def generate():
    # All congruences below apply to R = N-1 = 9+x²+y².
    rows = {3:1, 7:pow(25,-3,49), 31:4*pow(25,-2,31**2) % (31**2)}
    limit = 172
    for d in range(limit+1):
        for t in (1,4):
            off = t*25**d
            if any((r-off)%p==0 and (r-off)%(p*p)!=0 for p,r in rows.items()):
                continue
            p = next(p for p in range(7,128,4) if prime(p) and p not in rows and (off-9)%p)
            rows[p]=(off+p) % (p*p)
    xmods=[(1,4)]; ymods=[(2,4)]
    for p,r in rows.items():
        a,b = local_norm(r-9,p)
        xmods.append((a,p*p)); ymods.append((b,p*p))
    m5=5**5
    a=next(v for v in range(m5) if (v*v+9-625)%m5==0)
    xmods.append((a,m5)); ymods.append((0,m5))
    x,spacing=crt(xmods); y,_=crt(ymods)
    low=3**250
    x += max(0,(low-x+spacing-1)//spacing)*spacing
    number=10+x*x+y*y
    assert 9**250 <= number < 9**6250
    assert 25**(limit+1)>number and (number-1)%3125==625
    assert number%8==7 and gcd(1,gcd(x,y))==1
    for d in range(limit+1):
        for t in (1,4):
            rem=number-1-t*25**d
            assert any(rem%p==0 and rem%(p*p)!=0 for p in rows)
    return dict(n=str(number),x=str(x),y=str(y),depth=2,first_root=3,second_root=1,
                first_selected_root=1,upper_exponent_checked=limit,
                inert_primes=list(rows),target_minus_one_residues_mod_prime_squared=rows)
if __name__ == '__main__':
    result=generate()
    name=Path(__file__).with_name("certificate.json")
    name.write_text(json.dumps(result,indent=2)+'\n')
    print(name,result['inert_primes'],len(result['n']))
