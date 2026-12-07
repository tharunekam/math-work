"""Independently expand the exact Lean literals for the 98 exceptional Gram obstructions."""

from ast import literal_eval
import hashlib
import json
from pathlib import Path
import re


DIR = Path(__file__).resolve().parents[1] / "certificates/eleven-core/exceptional-lean"
PRIMES = (2,3,5,7,11,13,17,19)
PERMS = ((0,1,2,1),(1,2,0,1),(2,0,1,1),(0,2,1,-1),(1,0,2,-1),(2,1,0,-1))
CASES = re.compile(r"def raw(\d+) : Certificate := \{word:=(\d+),scale:=(-?\d+),"
                   r"factors:=(\[[^\n]*?\]),terms:=(\[[^\n]*\])\}\n"
                   r"theorem gram(\d+) : checked (\d+) (\d+) raw(\d+)=true")


def add(a, b, sign=1):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, 0) + sign * v
        if out[k] == 0:
            del out[k]
    return out


def mul(a, b):
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            out[u*v] = out.get(u*v, 0) + c*d
    return {k:v for k,v in out.items() if v}


def check(n, k, word, scale, factors, terms):
    assert n > 0 and 0 < k <= len(PRIMES) and scale != 0
    def distance(i,j):
        i, j = sorted((i % n, j % n))
        if i == j:
            return {}
        slot = i*(2*n-i-1)//2+j-i-1
        return {PRIMES[((word >> (3*slot)) & 7) % k]: 1}
    lhs = {1:scale}
    for a,b in factors:
        assert 0 <= a < k and 0 <= b <= k and b != a+1
        term = {PRIMES[a]:1}
        if b:
            term = add(term, {PRIMES[b-1]:1}, -1)
        lhs = mul(lhs, term)
    rhs = {}
    for packed, weight in terms:
        base, *sites = [(packed >> (4*j)) & 15 for j in range(7)]
        rows, cols = sites[:3], sites[3:]
        gram = [[add(add(distance(base,i), distance(base,j)), distance(i,j), -1) for j in cols] for i in rows]
        det = {}
        for a,b,c,sign in PERMS:
            det = add(det, mul(mul(gram[0][a],gram[1][b]),gram[2][c]),sign)
        multiplier = {}
        for key, value in weight:
            multiplier = add(multiplier,{key:value})
        rhs = add(rhs, mul(multiplier,det))
    assert lhs == rhs
    return len(lhs)


def main():
    inputs = sorted(DIR.glob("ExceptionalGramPage*.lean")) + [DIR / "ExceptionalGramCircle.lean"]
    assert len(inputs) == 17
    files, rows = [], []
    for path in inputs:
        raw = path.read_bytes()
        blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        files.append(dict(path=path.name,blob=blob))
        for case in CASES.finditer(raw.decode()):
            ident, word, scale, factors, terms, target, n, k, same = case.groups()
            assert ident == target == same
            factors, terms = literal_eval(factors), literal_eval(terms)
            nonzero = check(int(n),int(k),int(word),int(scale),factors,terms)
            rows.append(dict(id=int(ident),n=int(n),k=int(k),degree=len(factors),
                             weighted_minors=len(terms),nonzero_product_coefficients=nonzero))
    assert len({row["id"] for row in rows}) == len(rows) == 98
    weighted = sum(row["weighted_minors"] for row in rows)
    assert weighted == 599
    print(json.dumps(dict(source_checkpoint="07684304df0463bf3d7d09ee18952835db81ae89",
                          files=files,number_of_independent_signed_identities=len(rows),
                          weighted_minors=weighted,checks=rows,status="ALL_98_COEFFICIENTWISE_IDENTITIES"),indent=2))


if __name__ == "__main__":
    main()
