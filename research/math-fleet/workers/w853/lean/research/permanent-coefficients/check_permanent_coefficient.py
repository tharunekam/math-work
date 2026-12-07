#!/usr/bin/env python3
"""Direct polynomial multiplication versus embeddings and normalized graph coefficients."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import hashlib
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def multiply_linear(poly, c, b):
    nxt = [Fraction(0)] * (len(poly)+1)
    for j, a in enumerate(poly):
        nxt[j] += c*a
        nxt[j+1] -= b*a
    return nxt


def matrix(n, centered):
    a = [[4*i - 3*j + ((i+2)*(j+3) % 7) - 2 for j in range(n)] for i in range(n)]
    if centered and n:
        for row in a:
            row[-1] = -sum(row[:-1])
        a[-1] = [-sum(a[i][j] for i in range(n-1)) for j in range(n)]
    return a


def permanent_coeffs(a, c):
    n = len(a)
    coeff = [Fraction(0)]*(n+1)
    for p in permutations(range(n)):
        poly=[Fraction(1)]
        for i, j in enumerate(p):
            poly=multiply_linear(poly, c, a[i][j])
        for k, v in enumerate(poly):
            coeff[k]+=v
    return coeff


def embeddings_sum(a, n, k):
    embeds = list(permutations(range(n),k))
    return sum(math.prod(a[i][j] for i,j in zip(e,h)) for e in embeds for h in embeds)


def cycle_parts(p):
    parts=[]
    seen=set()
    for i in range(len(p)):
        if i in seen:
            continue
        part=[]
        j=i
        while j not in seen:
            seen.add(j); part.append(j); j=p[j]
        parts.append(part)
    return parts


def cycle_sum(a, n, k):
    data=[]
    for p in permutations(range(k)):
        parts=cycle_parts(p)
        if any(len(part)==1 for part in parts):
            continue
        labels=[]
        for vertex_values in product(range(n),repeat=len(parts)):
            edges=[None]*k
            for u,part in zip(vertex_values,parts):
                for i in part:
                    edges[i]=u
            labels.append(tuple(edges))
        data.append(((-1)**(k-len(parts)), labels))
    return sum(s*t*sum(math.prod(a[i][j] for i,j in zip(f,g)) for f in fs for g in gs)
               for s,fs in data for t,gs in data)


def signature(stem,name):
    s=(ROOT/(stem+".lean")).read_text()
    t=(ROOT/(stem+"Expected.lean")).read_text().split("def W853Expected : Prop :=",1)[1]
    bind,typ=s.split("theorem "+name+" ",1)[1].split(" := by",1)[0].split(" :\n",1)
    assert ("∀ "+bind+",\n"+typ).split()==t.split()


def test(n):
    perms=list(permutations(range(n)))
    counts={"completion_fibers":0,"ordered_subsets":0,"polynomial_coefficients":0,
            "normalized_cycle_coefficients":0}
    desc=1
    rows=[]
    for k in range(n+1):
        embeds=list(permutations(range(n),k))
        order=Counter(frozenset(e) for e in embeds)
        assert all(x==math.factorial(k) for x in order.values())
        counts["ordered_subsets"]+=len(order)
        for e in embeds:
            rest=Counter(tuple(p[i] for i in e) for p in perms)
            assert set(rest)==set(embeds)
            assert all(x==math.factorial(n-k) for x in rest.values())
            counts["completion_fibers"]+=len(rest)
    for center in [False,True]:
        a=matrix(n, center)
        sums=[embeddings_sum(a,n,k) for k in range(n+2)]
        assert sums[-1]==0
        for c in [Fraction(0),Fraction(-3,2),Fraction(1,n) if n else Fraction(0)]:
            poly=permanent_coeffs(a,c)
            assert poly==permanent_coeffs(list(zip(*a)),c)
            for k in range(n+2):
                fac=Fraction(math.factorial(max(n-k,0)),math.factorial(k))
                want=fac*c**max(n-k,0)*(-1)**k*sums[k]
                assert (poly[k] if k<=n else 0)==want
                counts["polynomial_coefficients"]+=1
        if center:
            c=Fraction(1,n) if n else Fraction(0)
            poly=permanent_coeffs(a,c)
            for k in range(n+1):
                z=cycle_sum(a,n,k)
                desc=math.prod(n-i for i in range(k))
                want=Fraction(n**k,desc)*Fraction((-1)**k,math.factorial(k))*z
                lhs=Fraction(n**n, math.factorial(n))*poly[k]
                assert lhs==want
                counts["normalized_cycle_coefficients"]+=1
                rows.append(str(lhs))
    return {"n":n,**counts,"normalized_centered_coefficients_checked":rows}


signature("PermanentCoefficient","permanent_coefficient_injections")
signature("CenteredPermanentCoefficient","centered_permanent_coefficient")
combined=(ROOT/"CenteredPermanentCoefficient.lean").read_text()
assert combined.startswith((ROOT/"CenteredDerangementCycles.lean").read_text())
assert (ROOT/"PermanentCoefficient.lean").read_text().split("namespace MathFleet.W853\n",1)[1] in combined
names=["PermanentCoefficient.lean","PermanentCoefficientExpected.lean",
       "CenteredPermanentCoefficient.lean","CenteredPermanentCoefficientExpected.lean"]
print(json.dumps({"normalized_expected_match":True,"component_sources_preserved":True,
                  "sources":{n:hashlib.sha256((ROOT/n).read_bytes()).hexdigest() for n in names},
                  "cases":[test(n) for n in range(6)]}, indent=2))
