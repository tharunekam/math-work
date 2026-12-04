"""Probe norm-preserving, two-sided Hurwitz quaternion rotations at chosen primes."""
from functools import lru_cache
from itertools import permutations, product
from math import isqrt


def qmul(q, t):
    a,b,c,d=q
    e,f,g,h=t
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)


@lru_cache(maxsize=None)
def numerators(p):
    """Doubled coordinates of every Hurwitz quaternion of norm p."""
    out=[]
    t=4*p
    for a in range(-isqrt(t),isqrt(t)+1):
        s=t-a*a
        for b in range(-isqrt(s),isqrt(s)+1):
            v=s-b*b
            for c in range(-isqrt(v),isqrt(v)+1):
                d=isqrt(v-c*c)
                if d*d+c*c==v and a%2==b%2==c%2==d%2:
                    out.extend((a,b,c,j) for j in {d,-d})
    return out


def canonical_rows(rows):
    normalized=[]
    for row in rows:
        if next(z for z in row if z)<0:
            row=tuple(-z for z in row)
        normalized.append(row)
    return tuple(sorted(normalized))


@lru_cache(maxsize=None)
def matrices(p):
    identity=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    h=numerators(p)
    initial=set()
    for l in h:
        basis=[qmul(l,e) for e in identity]
        for r in h:
            cols=[qmul(z,r) for z in basis]
            initial.add(canonical_rows(zip(*cols)))
    # Before and after each move, arbitrary permutations and signs are permitted.
    result=set()
    for m in initial:
        for perm in permutations(range(4)):
            for signs in product((-1,1),repeat=4):
                result.add(canonical_rows(tuple(row[j]*s for j,s in zip(perm,signs)) for row in m))
    return sorted(result)


def neighbors(z, primes):
    found=set()
    for p in primes:
        denom=4*p
        for m in matrices(p):
            a,b,c,d=z
            u=[a*A+b*B+c*C+d*D for A,B,C,D in m]
            if all(x%denom==0 for x in u):
                found.add(tuple(sorted(abs(x)//denom for x in u)))
    return sorted(found)


def rough(x,p):
    if x==0:return 1000
    for f in (2,p):
        while x%f==0:x//=f
    score=0
    i=2
    while i*i<=x:
        while x%i==0:
            x//=i
            score+=1
        i+=1
    return score+int(x>1)


def score(z):
    return min(rough(x,3)+rough(y,5) for x,y in permutations(z,2))


if __name__=='__main__':
    base=(2,3,5,7)
    for p in base:
        print('prime',p,'Hurwitz inputs',len(numerators(p)),'canonical matrices',len(matrices(p)),flush=True)
    for xy in [(103,202),(1009,1526),(2033,4002),(991,2830)]:
        z=tuple(sorted((3**3,7*5**2,*xy)))
        hood=neighbors(z,base)
        print('Q',z,'N',sum(t*t for t in z),'score',score(z),'one-step vertices',len(hood),
              'minimum one-step score',min(map(score,hood)),flush=True)
    from collections import deque
    for z in [(27,175,1009,1526),(27,175,2033,4002),(27,175,991,2830)]:
        queue=deque([z])
        path={z:None}
        while queue:
            state=queue.popleft()
            if score(state)==0:
                steps=[]
                while state is not None:
                    steps.append(state)
                    state=path[state]
                print('nonincreasing path',steps[::-1],flush=True)
                break
            for child in neighbors(state,base):
                if score(child)<=1 and child not in path:
                    path[child]=state
                    queue.append(child)
        else:
            raise ArithmeticError('expected finite path not found')
    source=(14641,531441,2734375,21208998746)
    target=(1,1,11335659945,17925525074)
    all_images=neighbors(source,(2,3,5,7,11,13))
    assert sum(i*i for i in source)==sum(i*i for i in target) and score(target)==0
    assert [z for z in all_images if score(z)<=1]==[source]
    print('isolated source',source,'neighbor count',len(all_images),'target',target)
