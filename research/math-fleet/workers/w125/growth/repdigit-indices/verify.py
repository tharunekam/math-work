"""Independent exact check of the A087597 decimal-repdigit classification certificate."""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

cert = json.loads(Path(__file__).with_name("certificate.json").read_text())
Q = 10 ** 9

def add(*polys):
    return tuple(sum((p[i] for p in polys if i < len(p)), F(0)) for i in range(max(map(len, polys))))

def mul(p, q):
    return tuple(sum((p[i]*q[k-i] for i in range(len(p)) if 0 <= k-i < len(q)), F(0))
                 for k in range(len(p)+len(q)-1))

def same(left, right):
    assert all(not x for x in add(left, tuple(-v for v in right)))

def append(p, digits, repeated=False):
    v = int(digits or "0")
    if repeated:
        assert len(digits) == 9
        return add(mul(p, (0, 1)), (-F(v,Q-1), F(v,Q-1)))
    return add(mul(p, (10**len(digits),)), (v,))

def edges(word, previous):
    result = []
    for ch in word:
        if previous is not None:
            result.append(str(abs(int(ch)-int(previous))))
        previous = ch
    return "".join(result), previous

def words(row):
    digit, k = row["digit"], row["seed"]
    u, v, w, y, z = row["words"]
    a,b,c,h = map(int,row["polynomial"])
    assert (u+v+w+y+z)[0] != "0" and (u+w+z)[0] != "0"
    # Prove the printed word's value as a polynomial in X=Q^e.
    value = (0,)
    for part,repeated in ((u,False),(v,True),(w,False),(y,True),(z,False)):
        value = append(value, part, repeated)
    index = (-F(digit,9), F(digit*10**k,9))
    same(value, mul((F(1,2),), mul(index, add(index,(1,)))))
    # Compute edge word as a polynomial in Z=Q^(e-1), keeping first copies explicitly.
    output, previous = (0,), None
    for part,repeated in ((u,False),(v,False),(v,True),(w,False),(y,False),(y,True),(z,False)):
        gap, new_previous = edges(part, previous)
        if repeated:
            assert new_previous == previous and len(gap) == 9
        output = append(output, gap, repeated)
        previous = new_previous
    same(output,(F(c,h), F(b*Q,h), F(a*Q*Q,h)))
    g,_ = edges(u+w+z,None)
    assert h*int(g or "0") == a+b+c

def is_prime(p):
    return isinstance(p,int) and p>=3 and p%2 and all(p%i for i in range(3,isqrt(p)+1,2))

def rejects(row, x, p):
    a,b,c,h = map(int,row["polynomial"])
    assert h%p
    v = (8*((a*x+b)*x+c)+h)*h % p
    return pow(v,(p-1)//2,p) == p-1

def constrain(row, candidates, witnesses, step, offset, modulus):
    # Candidate t has e=step*t+offset. Validate periodicity before examining any finite list.
    candidates = set(candidates)
    for p in witnesses:
        assert is_prime(p) and pow(Q,step*modulus,p)==1
        candidates={t for t in candidates if not rejects(row,pow(Q,step*t+offset,p),p)}
    return candidates

rows = {(r["digit"],r["seed"]):r for r in cert["rows"]}
assert sorted(rows) == [(d,k) for d in (1,8) for k in range(3,12)]
exceptions={(1,11),(8,10)}
for key,row in rows.items():
    words(row)
    L=row["period"]
    remaining=constrain(row, range(L), row["primes"],1,0,L)
    assert remaining == ({27719} if key in exceptions else set())
    if key in exceptions:
        assert L==27720
        a,b,c,h=map(int,row["polynomial"])
        A,B,C=8*a,8*b,8*c+h
        H,delta=A*h,B*B-4*A*C
        assert 10**20<A<10**29 and -10**20<B<0 and C==-1388417507 and h==333333333
        assert H<10**37 and H%27==0 and H%81!=0 and 0<delta<10**40 and 2*A+B>A
M=27720
for entry in cert["lifts"]:
    factor=entry["factor"]
    for key,witnesses in (((1,11),entry["one"]),((8,10),entry["eight"])):
        assert constrain(rows[key],range(factor),witnesses,M,-1,factor)=={0}
    M*=factor
assert M==int(cert["final_multiple"]) and M>10**144
small=[]
for digit in range(1,10):
    for length in (1,2):
        n=int(str(digit)*length)
        g,_=edges(str(n*(n+1)//2),None)
        disc=8*int(g or "0")+1
        if isqrt(disc)**2==disc:
            small.append((digit,length))
assert small==[(1,1),(1,2),(2,1),(3,1),(3,2),(4,1),(6,1),(6,2),(7,1),(8,1),(9,1)]
print(f"PASS: {len(rows)} symbolic identities, {len(cert['lifts'])} modular lifts, "
      f"{len(str(M))}-digit modulus, {len(small)} exact repdigit-index hits.")
