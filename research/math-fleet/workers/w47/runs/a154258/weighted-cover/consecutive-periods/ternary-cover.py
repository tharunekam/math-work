"""Integer and Fraction replay of every finite ternary tower layer and the tail."""
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import json
from pathlib import Path

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def floor_cube(n):
    a=1
    while (a+1)**3<=n: a+=1
    return a
def caps(p,h):
    m=h//3
    return min(Q(2,m),max(Q(10,m*floor_cube(m)),Q(48,p)))
def finite_cells(h,p):
    fib=[0,1]
    for _ in range(2*h-2): fib.append(sum(fib[-2:])%p)
    cell=[]
    for a in range(3):
        for b in range(3):
            counts=Counter((fib[2*i]+fib[2*j]**2)%p
                 for i in range(a,h,3) for j in range(b,h,3))
            cell.append(max(counts.values()))
    return cell
def main():
    receipt=json.loads((Path(__file__).parent/'ternary-cover.json').read_text())
    masses=[Q(0) for _ in range(9)]
    lucas=1
    for stage in receipt['stages']:
        j=stage['j']
        h=3**j
        B=lucas**2+3
        lucas*=B
        assert B==int(stage['B'])
        bound=stage['prime_cutoff']
        known=[q for q in range(2*h+1,bound+1,2*h) if B%q==0 and prime(q)]
        assert known==stage['known']
        residue=B
        for p in [2]+known:
            while residue%p==0: residue//=p
        u=0
        while (bound+1)**(u+1)<=residue: u+=1
        assert u==stage['unknown_number_bound'] and residue==int(stage['unknown_remaining'])
        layer=[u*caps(bound+1,h) for _ in range(9)]
        for p in known:
            if j<=6:
                vals=finite_cells(h,p)
                record=next(v for v in receipt['known_prime_cell_maxima'] if v['p']==p)
                assert vals==record['max_counts']
                rates=[Q(x,(h//3)**2) for x in vals]
            else:
                rates=[caps(p,h)]*9
            layer=[x+y for x,y in zip(layer,rates)]
        assert layer==[Q(int(n),int(d)) for n,d in stage['cell_bound']]
        masses=[x+y for x,y in zip(masses,layer)]
    tail1=Q(130,81)*Q(1,27)*Q(10,3)
    tail2=Q(24,3**9)*(Q(29,2)*Q(3,2)+Q(3,2)*Q(3,4))
    lower=1-max(masses)-tail1-tail2
    assert lower==Q(959971429,6198845922)>Q(3,20)
    print('Fixed-phase upper costs:',masses)
    print('Analytic tails:',tail1,tail2)
    print('Every ternary phase frame survives by at least',lower)
if __name__=='__main__':
    main()
