"""Certified 5-adic logarithms of six rational grid differences, modulo 625."""
from fractions import Fraction as Q
from pathlib import Path
import itertools
import json
import math

DEG=15
MOD=5**6
OUT=5**4
F=[0,-36,0,49,0,-14,0,1]
MONOMIALS=[(1,0),(0,1),(3,0),(2,1),(1,2),(0,3)]

def translated(f,j):
    return [sum(f[n]*math.comb(n,k)*j**(n-k) for n in range(k,len(f))) for k in range(len(f))]

def scalar(x):
    return [x%MOD]+[0]*DEG

def scaled(v,s):
    return [s*x%MOD for x in v]

def add(x,y):
    return [(a+b)%MOD for a,b in zip(x,y)]

def times(x,y):
    return [sum(x[i]*y[k-i] for i in range(k+1))%MOD for k in range(DEG+1)]

def subst(f,v):
    val=scalar(0)
    for c in reversed(f):val=add(times(val,v),scalar(c))
    return val

def divide(x,y):
    assert y[0]%5
    z=scalar(0)
    inv=pow(y[0],-1,MOD)
    for k in range(DEG+1):z[k]=(x[k]-sum(z[i]*y[k-i] for i in range(k)))*inv%MOD
    return z

def v5(n):
    assert n
    s=0
    while n%5==0:n//=5;s+=1
    return s

def integrate(row):
    res=0
    for k,c in enumerate(row):
        h=k+1;e=v5(h)
        assert c%5**min(6,(k+1)//2)==0
        assert c%5**e==0
        res+=(-1)**(k+1)*(c//5**e)*pow(h//5**e,-1,OUT)
    return res%OUT

def log_row(r,j,swap):
    lam=1/r if swap else r
    want=scalar(0)
    for k,c in enumerate(translated(F,2)):
        val=lam*c*5**k
        assert val.denominator%5
        want[k]=val.numerator*pow(val.denominator,-1,MOD)%MOD
    fs=translated(F,j)
    assert fs[0]==0 and fs[1]%5
    delta=scalar(0)
    # Linear coefficient is a unit and the unknown series has constant zero.
    for k in range(1,DEG+1):
        err=(want[k]-subst(fs,delta)[k])%MOD
        delta[k]=err*pow(fs[1],-1,MOD)%MOD
    assert subst(fs,delta)==want
    D=subst([k*fs[k] for k in range(1,len(fs))],delta)
    x=scalar(2);x[1]=5
    y=add(scalar(j),delta)
    if swap:x,y=y,x
    row=[]
    for d,e in MONOMIALS:
        poly=scalar(1)
        for _ in range(d):poly=times(poly,x)
        for _ in range(e):poly=times(poly,y)
        entry=-fs[1]*integrate(divide(poly,D))%OUT
        assert entry%5==pow(x[0],d,5)*pow(y[0],e,5)%5
        row.append(entry)
    return row

def determinant(M):
    v=0
    for s in itertools.permutations(range(len(M))):
        inversions=sum(s[i]>s[j] for i in range(len(M)) for j in range(i+1,len(M)))
        v+=(-1)**inversions*math.prod(M[i][j] for i,j in enumerate(s))
    return v

def main():
    tasks=json.loads((Path(__file__).resolve().parent.parent/'length7-local'/'local.json').read_text())['rows']
    residue=[[x**k*y**l for k,l in MONOMIALS] for x,y in [(2,0),(2,1),(2,-1),(0,2),(1,2),(-1,2)]]
    assert determinant(residue)==-576
    out=[]
    for t in tasks:
        r=Q(t['b'],t['a'])
        rows=[log_row(r,j,swap) for swap in (False,True) for j in (0,1,-1)]
        det=determinant(rows)%OUT
        assert det%5==4
        out.append({'ratio':str(r),'normalized_5adic_logs_mod_625':rows,'det_mod_625':det,'dimension':6})
    return {'universal_residue_determinant':-576,'rows':out}
if __name__=='__main__':print(json.dumps(main(),indent=2))
