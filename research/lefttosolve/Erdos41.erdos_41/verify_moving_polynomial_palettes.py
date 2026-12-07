"""Check the local uniform palette bound and modular physical fourth moment."""
from itertools import combinations_with_replacement,product
from collections import Counter
from random import Random

def prime(p):
    return p>=2 and all(p%d for d in range(2,int(p**.5)+1))

def b4(xs):
    sums=set()
    for r in combinations_with_replacement(xs,4):
        total=sum(r)
        if total in sums:return False
        sums.add(total)
    return True

def main():
    counts=[0]*5
    for h in (2,3,4):
        for p in range(h+1,90):
            if not prime(p) or (p-1)%h:continue
            for cs in product(range(p),repeat=h-2):
                images=[(pow(i,h,p)+sum(c*pow(i,j+1,p) for j,c in enumerate(cs)))%p for i in range(p)]
                assert len(set(images))<=p-(p-1)//h
                k=(p-1)//h
                assert all(sum(pow(x,j,p) for x in images)%p==0 for j in range(1,k))
                assert sum(pow(x,k,p) for x in images)%p==p-1
                counts[h]+=1
    rng=Random(48); checks=0
    for _ in range(100):
        xs=[0]
        for x in rng.sample(range(1,300),50):
            if b4(xs+[x]):xs.append(x)
            if len(xs)==6:break
        n=len(xs);R=max(xs)-min(xs);raw=Counter(a+b-c-d for a,b,c,d in product(xs,repeat=4))
        for M in range(1,151):
            assert M*sum(v for d,v in raw.items() if d%M==0)<=16*R+6*M*n**3
            checks+=1
    print(f'{counts[2:]} normalized polynomials by degree 2/3/4; {checks} physical B4 modular energy bounds passed')

if __name__=='__main__':main()
