"""Compare all path chord polynomials with products of Laurent position differences."""
from collections import Counter
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "matching_rigidity"))
from thirteen_path_model import words,model

def normalized(listing):
    return {k:v for k,v in listing.items() if v}

def check(word, stored):
    ranks = sorted(set(word)-{0})
    zero = (0,)*len(ranks)
    vector = list(zero)
    position=Counter()
    points={5:position.copy()}
    path=[(5+6*j)%13 for j in range(13)]
    for step,head in enumerate(path[1:]):
        if step:
            # Two path steps move one hull side backwards from the tail of the earlier step.
            label=word[(path[step-1]-1)%13]
            vector[ranks.index(label)]+=1
        position[tuple(vector)]+=(-1)**step
        points[head]=position.copy()
    for (i,size), coefficients in stored.items():
        displacement=points[(i+size)%13].copy()
        displacement.subtract(points[i])
        product=Counter()
        for u,a in displacement.items():
            for v,b in displacement.items():
                exponent=tuple(x-y for x,y in zip(u,v))
                product[exponent]+=a*b
        # Each nonconstant cosine contributes an equal pair of reciprocal monomials.
        doubled=Counter()
        for exponent,co in coefficients.items():
            doubled[exponent]+=co
            doubled[tuple(-v for v in exponent)]+=co
        assert normalized({e:2*c for e,c in product.items()})==normalized(doubled)
    return len(stored)

if __name__=='__main__':
    count=total=0
    for word,*_ in words():
        record=model(word)
        assert record is not None
        count+=1
        total+=check(word,record[2])
    assert count==153 and total==153*78
    print("Full path words checked:", count)
    print("Exact Laurent identities for squared chord expressions:", total)
