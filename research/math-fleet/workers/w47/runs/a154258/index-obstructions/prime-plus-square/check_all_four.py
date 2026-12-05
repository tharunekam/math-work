"""Enumerate every irredundant <=4-column obstruction for Fibonacci-square rows.

Needs Python 3 and SymPy. The input tables are only read after enumeration.
SymPy supplies factorizations. Pocklington certificates with full n-1
factorization and independently evaluated modular powers prove primality.
"""
from functools import cache
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import json
from sympy import factorint

HERE = Path(__file__).resolve().parent
F = [0, 1]
for _ in range(650):
    F.append(F[-1] + F[-2])

@cache
def prime_certificate(p):
    if p in (2, 3):
        return True
    if p < 2 or p % 2 == 0:
        return False
    factors = checked_factorization(p - 1)
    # For each prime divisor q of p-1, find a Pocklington witness.
    for q in factors:
        for a in range(2, p):
            if pow(a, p-1, p) != 1:
                return False
            if gcd(pow(a, (p-1)//q, p)-1, p) == 1:
                break
        else:
            return False
    return True

@cache
def checked_factorization(d):
    assert d >= 1
    f = {int(p): int(e) for p,e in factorint(d).items()}
    assert prod(p**e for p,e in f.items()) == d
    assert all(e > 0 and prime_certificate(p) for p,e in f.items())
    return f

@cache
def fib_period(p):
    a,b = 0,1
    k = 0
    while True:
        a,b = b,(a+b)%p
        k += 1
        if (a,b) == (0,1):
            return k

def complete_period(C, parity):
    a,m,T = parity,2,3
    for p,r in C:
        a += m * ((r-a)*pow(m,-1,p)%p)
        m *= p
        T = lcm(T, fib_period(p))
    equalities = {}
    x,y = 0,1
    for t in range(T):
        residual = (a-x*x)%m
        if gcd(residual,m) == 1:
            return None
        if residual in {2, *(p for p,_ in C)}:
            equalities.setdefault(str(residual),[]).append(t)
        x,y = y,(x+y)%m
    assert (x,y) == (0,1)
    return a,m,T,equalities

def enumerate_covers(parity):
    indices = [t for t in range(2,len(F)) if (t%3 == 0) == bool(parity)]
    completed = set()
    visited = set()
    def visit(selected):
        S = tuple(sorted(selected))
        if S in visited:
            return
        visited.add(S)
        missed = [t for t in indices if all(F[t]**2%p != r for p,r in S)]
        if not missed:
            # Full-period test independently of all archived outcomes.
            assert complete_period(S,parity) is not None
            completed.add(S)
            return
        left = 4-len(S)
        if not left:
            return
        used_primes = {p for p,_ in S} | {2}
        candidates = set()
        if left == 1:
            # Test a longer gcd than the first enumeration.
            assert len(missed) >= 2
            t = missed[0]
            value = gcd(*(F[u]**2-F[t]**2 for u in missed[1:48]))
            for p in checked_factorization(value):
                if p not in used_primes:
                    candidates.add((p,F[t]**2%p))
        else:
            # Change the last pigeonhole witness independently of the JS tree.
            assert len(missed) >= left+2
            marks = missed[:left] + [missed[left+1]]
            for t,u in combinations(marks,2):
                for d in (F[u]-F[t],F[u]+F[t]):
                    for p in checked_factorization(d):
                        if p not in used_primes:
                            candidates.add((p,F[t]**2%p))
        for c in sorted(candidates):
            visit(S+(c,))
    visit(())
    minimal = {s for s in completed if not any(set(t)<set(s) for t in completed)}
    return minimal,len(visited)

def main():
    both = []
    for parity,tag in enumerate(("even","odd")):
        result,nodes = enumerate_covers(parity)
        expected = json.loads((HERE/f"four-all-{tag}.json").read_text())["classes"]
        assert result == {tuple(map(tuple,row["classes"])) for row in expected}
        for row in expected:
            C = tuple(map(tuple,row["classes"]))
            assert complete_period(C,parity) == (
                int(row["a"]),int(row["m"]),row["period"],row["prime_equalities"])
        both.append(result)
        print(tag,nodes,"states in the alternative search;",len(result),"minimal covers")
    unions = set()
    for s in both[0]:
        for t in both[1]:
            columns = set(s)|set(t)
            if len(columns)<=4 and len({p for p,r in columns})==len(columns):
                unions.add(frozenset(columns))
    minimal = {s for s in unions if not any(t<s for t in unions)}
    odd = json.loads((HERE/"four-all-odd-modulus.json").read_text())
    assert minimal == {frozenset(map(tuple,row["classes"])) for row in odd}
    for row in odd:
        C = tuple(map(tuple,row["classes"]))
        for parity in (0,1):
            a,m,T,exc = complete_period(C,parity)
            assert a%(m//2) == int(row["a"]) and m//2 == int(row["m"])
            assert not exc
    print("All nine odd-modulus CRT projections, exact periods and exceptional equalities verified.")
    print("Proved primality by full Pocklington recursion:",prime_certificate.cache_info())

if __name__ == "__main__":
    main()
