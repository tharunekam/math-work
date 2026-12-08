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


def examine(n,mode):
    data=local_data(n,mode)
    factor,certificate=separation(n,data[2],data[3])
    if factor:
        if n%factor or not 1<factor<n:
            raise AssertionError("not a factor")
        return examine(factor,mode)+examine(n//factor,mode)
    return [{"N":str(n),"separation":certificate,"profile":profile(n,mode,data)}]


if __name__=="__main__":
    source=Path(__file__).resolve().parent
    mode=int(sys.argv[1])
    row=next(r for r in json.loads((source/"triple-7-11-37-initial-orders.json").read_text()) if r["mode"]==mode)
    n=int(row["residual"])
    leaves=examine(n,mode)
    cutoff=2*(10000000+1)*row["order"]+1
    known=[{"p":p,"profile":profile(p,mode,local_data(p,mode))} for p,_ in row["found"]]
    for leaf in leaves:
        m=int(leaf["N"])
        bound,k=1,0
        while bound*cutoff<=m:
            k+=1
            bound*=cutoff
        leaf["factor_bound"]=k
    combined=[[sum(z["profile"]["phase_maxima"][h][j] for z in known)+sum(z["factor_bound"]*z["profile"]["phase_maxima"][h][j] for z in leaves) for j in range(6)] for h in range(2)]
    record={"mode":mode,"core":[7,11],"q":37,"known":known,"leaves":leaves,"upper":combined}
    Path(sys.argv[2]).write_text(json.dumps(record,separators=(",",":"))+"\n")
    print(json.dumps({"mode":mode,"upper":combined,"leaves":[[x["factor_bound"],x["separation"]["A"],x["separation"]["B"],x["separation"]["gcd"]] for x in leaves]}),flush=True)
