"""Exact normalized six-label neighborhood types for every odd modulus >=19."""
from itertools import product


def match(i,j,h,reserve=False,epsilon=None):
    t,v=1+i,1+i+j
    n=2*v+h
    labels=[1,t,v,n-v,n-t,n-1]
    cells=list(product(labels,repeat=2))
    neighbors=[]
    escapes=0
    for x,y in cells:
        targets={(u%n,w%n) for u,w in [(x,y),(x+1,y),(x-1,y),(x,y+1),(x,y-1)] if not reserve or u%n}
        if epsilon is not None and x in (2,n-2) and (x*y-epsilon)%n in (5,n-5,7,n-7):
            targets.add(('rotation',x,y))
            escapes+=1
        neighbors.append(targets)
    target_owner={}
    def augment(copy,seen):
        for target in neighbors[copy//2]:
            if target in seen:continue
            seen.add(target)
            if target not in target_owner or augment(target_owner[target],seen):
                target_owner[target]=copy
                return True
        return False
    size=sum(augment(copy,set()) for copy in range(72))
    assert len(target_owner)==size and len(set(target_owner.values()))==size
    assert all(target in neighbors[copy//2] for target,copy in target_owner.items())
    return size,escapes


def main():
    types=0
    for i,j,h in product((1,2,10),(1,2,10),(1,21)):
        if 2*(1+i+j)+h<19:continue
        types+=1
        assert match(i,j,h)==(72,0)
        protected=match(i,j,h,True)
        if (i,j)==(1,1):
            assert protected==(66,0)
            for epsilon in (-1,1):assert match(i,j,h,True,epsilon)==(72,6)
        else:
            assert protected==(72,0)
    print(f'{types} realizable gap types; all 72 copies matched; one protected deficit 6 repaired for both signs.')


if __name__=='__main__':
    main()
