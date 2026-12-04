"""Compare actual permutation inversions and residue characters to the producer."""
import json
import sys
from itertools import product
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[2] / 'root' / 'jacobi-review'
sys.path.insert(0,str(root))
from jacobi_sign import automorphism_sign


def char(b,p):
    x=pow(b,(p-1)//2,p)
    return -1 if x==p-1 else x


def mm(a,b):
    return [[sum(u*v for u,v in zip(row,col)) for col in zip(*b)] for row in a]


def brute(ds,t):
    pts=list(product(*(range(q) for q in ds)))
    ix={x:j for j,x in enumerate(pts)}
    perm=[ix[tuple(sum(a*b for a,b in zip(row,x))%q for row,q in zip(t,ds))] for x in pts]
    if len(set(perm))<len(perm):
        return 0
    # Fenwick inversion parity, independent of permutation cycles.
    tree=[0]*(len(perm)+1)
    parity=0
    for before,y in enumerate(perm):
        i=y+1
        leq=0
        while i:
            leq+=tree[i]
            i-=i&-i
        parity^=(before-leq)&1
        i=y+1
        while i<len(tree):
            tree[i]+=1
            i+=i&-i
    return -1 if parity else 1


def check(ds,t,want):
    assert all(t[i][j]*ds[j]%ds[i]==0 for i in range(len(ds)) for j in range(len(ds)))
    assert brute(ds,t)==want,(ds,t,want)
    try:
        val=automorphism_sign(ds,t)
    except ValueError:
        assert want==0
    else:
        assert val==want!=0


def main():
    counts={}
    def run(name,ds,t,value):
        check(ds,t,value)
        tally=counts.setdefault(name,{'nonunits':0,'positive':0,'negative':0})
        tally[{-1:'negative',0:'nonunits',1:'positive'}[value]]+=1
    for a,b in product(range(-3,4),repeat=2):
        gauss=[[a,-b],[b,a]]
        c3=char(a*a+b*b,3)
        c5=char(a-2*b,5)
        # Gaussian 3 is inert and P=(2+i) is split with i=-2 mod P.
        for e in (1,2,3):
            run('gaussian_inert',[3**e,3**e],gauss,c3**e)
        for e in range(1,5):
            q=5**e
            roots=[r for r in range(3,q,5) if (r*r+1)%q==0]
            assert len(roots)==1
            run('gaussian_split',[q],[[a+b*roots[0]]],c5**e)
        # Column Smith identities for (3)(2+i)^e, e=1,2.
        for e,h,u,ui,v,fac in [
                (1,[[6,-3],[3,6]],[[0,1],[-1,2]],[[2,-1],[1,0]],[[1,-2],[0,1]],5),
                (2,[[9,-12],[12,9]],[[-1,1],[-4,3]],[[3,-1],[4,-1]],[[1,-7],[0,1]],25)]:
            assert mm(u,ui)==[[1,0],[0,1]] and mm(mm(u,h),v)==[[3,0],[0,3*fac]]
            run('gaussian_mixed',[3,3*fac],mm(mm(u,gauss),ui),c3*c5**e)
        # O_Q(sqrt(-6)), P=(3,sqrt(-6)), P^2=(3), residue F3.
        for e in range(1,6):
            l=e//2
            run('ramified_over_three',[3**l,3**(e-l)],[[a,b],[-6*b,a]],char(a,3)**e)
    check([3,15],[[5,0],[0,2]],-1)
    check([1,5],[[0,0],[0,2]],-1)
    check([1,1],[[0,0],[0,0]],1)
    check([3,3,15],[[0,1,0],[1,0,0],[0,0,2]],-1)
    for d,t in [([3,9],[[1,0],[1,1]]),([9,3],[[1,0],[0,1]]),([2],[[1]])]:
        try:
            automorphism_sign(d,t)
        except ValueError:
            continue
        raise AssertionError('invalid input accepted')
    print(json.dumps({'ideal_controls':counts,'edge_cases':7},sort_keys=True,indent=2))


if __name__=='__main__':
    main()
