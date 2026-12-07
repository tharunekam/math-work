"""Integer audit of the orbit divisibility bound for ordered modular sum histograms."""
import hashlib
import itertools
import json
import math

def histogram(row, q, h):
    values=[0]*q
    for site in row:
        values[site%q]+=1
    ans=[1]+[0]*(q-1)
    for _ in range(h):
        ans=[sum(ans[(r-a)%q]*count for a,count in enumerate(values) if count) for r in range(q)]
    return ans

def check(row,q,h):
    n=len(row);mass=n**h;step=math.factorial(h);cells=histogram(row,q,h)
    assert sum(cells)==mass
    marked=sum(v%step!=0 for v in cells)
    repeats=math.comb(n+h-1,h)-math.comb(n,h)
    assert marked<=repeats
    if h==3:
        assert repeats==n*n
        alternate=[0]*q
        types=[[0]*q for _ in range(3)]
        for a,b,c in itertools.combinations_with_replacement(range(n),3):
            t=len({a,b,c})-1;r=(row[a]+row[b]+row[c])%q
            types[t][r]+=1
            alternate[r]+=(1,3,6)[t]
        assert cells==alternate
        assert sum(types[0])==n and sum(types[1])==n*(n-1)
    residue=mass%(q*step)
    energy=sum((q*v-mass)**2 for v in cells)
    rhs=q*residue*(q*step-residue)
    assert energy+q*q*(step*step//4)*marked>=rhs
    return int(rhs>q*q*(step*step//4)*repeats)

def main():
    checks=positive=0;examples={}
    for n in range(1,10):
        rows=[tuple(range(n)),tuple(i*i-3*i+2 for i in range(n)),tuple(7**i+3 for i in range(n)),tuple(0 for _ in range(n))]
        for row in rows:
            for h in (2,3,4):
                for q in range(1,64):
                    positive+=check(row,q,h)
                    checks+=1
    for q in range(1,90):
        row=(0,1,4,14)
        s=histogram(row,q,3)
        if q in (20,40,60):
            examples[str(q)]={'ordered_energy':sum((q*v-64)**2 for v in s),'residue':64%(6*q),'exceptional_cells':sum(v%6!=0 for v in s)}
        positive+=check(row,q,3);checks+=1
    print(json.dumps({'allChecksPassed':True,'cases':checks,'positiveUniversalBounds':positive,'orders':[2,3,4],'examples':examples,'sourceSHA256':hashlib.sha256(open(__file__,'rb').read()).hexdigest()},indent=2))
if __name__=='__main__': main()
