"""Exact cross-difference certificate for each prime factor in a mixed Fibonacci period."""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys

from flint import fmpz_mod_poly_ctx


def local_data(n, mode, core=77, q=37):
    b = 2 * mode * core
    period = b*q
    fib = [0, 1]
    for _ in range(2, period+2):
        fib.append((fib[-1]+fib[-2]) % n)
    if fib[period:period+2] != [0, 1]:
        raise ValueError("wrong composite Fibonacci return")
    def cell(values):
        differences = set()
        for x, y in combinations(values, 2):
            v = (x-y) % n
            if v:
                differences.add(min(v,n-v))
        return values, differences, max(Counter(values).values())
    ordinary = {a:cell(fib[a:period:b]) for a in range(0,b,2) if mode == 1 or a%3}
    squares = {t:cell([x*x % n for x in fib[t:period:b]]) for t in range(b)}
    A = {0}.union(*(x[1] for x in ordinary.values()))
    B = {0}.union(*(x[1] for x in squares.values()))
    return ordinary, squares, A, B


def monic_product(ring, values):
    polys = [ring([-v,1]) for v in values]
    while len(polys)>1:
        polys = [polys[i]*polys[i+1] if i+1<len(polys) else polys[i] for i in range(0,len(polys),2)]
    return polys[0]


def separation(n, A, B):
    rep = {}
    for x in A | B:
        v = x*x % n
        if v in rep and x!=rep[v]:
            g = gcd(x-rep[v], n)
            if not 1<g<n:
                raise AssertionError("improper square collision")
            return g, None
        rep[v]=x
    aa = sorted({x*x % n for x in A})
    bb = {x*x % n for x in B}
    common = sorted(set(aa)&bb)
    outside = sorted(bb-set(aa))
    ring = fmpz_mod_poly_ctx(n)
    poly = monic_product(ring, aa)
    derivative = poly.derivative()
    result = 1
    blocks=[]
    for values, function, skip_own in [(outside,poly,False),(common,derivative,True)]:
        for i in range(0,len(values),8192):
            block = values[i:i+8192]
            evaluated = list(map(int,function.multipoint_evaluate(block)))
            for j in {0,len(block)//2,len(block)-1}:
                direct=1
                for a in aa:
                    if skip_own and block[j]==a:
                        continue
                    direct=direct*(block[j]-a)%n
                if direct!=evaluated[j]:
                    raise AssertionError("direct check differs")
            prod=1
            for v in evaluated:
                prod=prod*v%n
            g=gcd(prod,n)
            if g>1:
                if g<n:
                    return g, None
                for point,value in zip(block,evaluated):
                    g=gcd(value,n)
                    if 1<g<n:
                        return g, None
                    if g==n:
                        for a in aa:
                            if a!=point:
                                x=gcd(n,a-point)
                                if 1<x<n:
                                    return x, None
                raise ArithmeticError("nonunit could not be isolated")
            result=result*prod%n
            blocks.append([skip_own,len(block),str(prod)])
    return None,{"A":len(aa),"B":len(bb),"common":len(common),"blocks":blocks,"cross_product_mod_n":str(result),"gcd":str(gcd(result,n))}


def profile(n, mode, data):
    ordinary,squares,A,B=data
    common=(A&B)-{0}
    best=[[0]*6 for _ in range(2)]
    direct_cells=0
    total=0
    for a,(av,ad,am) in ordinary.items():
        ac=ad&common
        for t,(tv,td,tm) in squares.items():
            total+=1
            if ac.isdisjoint(td):
                high=am*tm
            else:
                direct_cells+=1
                high=max(Counter((x+y)%n for x in av for y in tv).values())
            for h in range(2):
                if (a-2-2*h)%(2 if mode==1 else 6):
                    continue
                for j in range(6):
                    if (t-j)%(2 if mode==1 else 6)==0:
                        best[h][j]=max(best[h][j],high)
    if min(min(row) for row in best)<1:
        raise AssertionError("empty phase")
    return {"phase_maxima":best,"cells":total,"direct_cells":direct_cells}


def examine(n, mode, core):
    data = local_data(n, mode, core)
    factor, certificate = separation(n, data[2], data[3])
    if factor:
        if n % factor or not 1 < factor < n:
            raise AssertionError("not a factor")
        return examine(factor, mode, core) + examine(n // factor, mode, core)
    return [{"N": str(n), "separation": certificate, "profile": profile(n, mode, data)}]


def certify(row):
    mode = row["mode"]
    a, b, q = row["S"]
    assert q == 37 and mode*a*b*q == row["index"]
    leaves = examine(int(row["residual"]), mode, a*b)
    known = []
    for p in row["certified_explicit"]:
        known.append({"p": p, "profile": profile(int(p), mode, local_data(int(p), mode, a*b))})
    lower = 2*row["index"]*row["first_multiplier"]+1
    product = 1
    for leaf in leaves:
        n = int(leaf["N"])
        product *= n
        value, cap = 1, 0
        while value*lower <= n:
            value *= lower
            cap += 1
        leaf["distinct_cap"] = min(cap, row["ordered_prime_cap"])
    assert product == int(row["residual"])
    def upper(h, j):
        groups = sorted(((v["profile"]["phase_maxima"][h][j],v["distinct_cap"]) for v in leaves), reverse=True)
        budget = row["ordered_prime_cap"]
        result = sum(v["profile"]["phase_maxima"][h][j] for v in known)
        for multiplicity, count in groups:
            active = min(budget, count)
            result += active*multiplicity
            budget -= active
        return result
    return {"index":row["index"], "S":row["S"], "mode":mode, "known":known, "leaves":leaves,
            "ordered_prime_cap":row["ordered_prime_cap"], "upper":[[upper(h,j) for j in range(6)] for h in range(2)]}


if __name__ == "__main__":
    source = Path(__file__).resolve().parent
    rows = json.loads((source/"nine-exact-triple-ceilings.json").read_text())
    row = next(x for x in rows if x["index"] == int(sys.argv[1]))
    record = certify(row)
    Path(sys.argv[2]).write_text(json.dumps(record,separators=(",",":"))+"\n")
    print(json.dumps({"index":row["index"],"upper":record["upper"],"leaves":[[x["distinct_cap"],x["separation"]["A"],x["separation"]["B"],x["separation"]["gcd"]] for x in record["leaves"]]}),flush=True)
