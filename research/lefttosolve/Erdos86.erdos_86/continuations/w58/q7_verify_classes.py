"""Independent isomorphism check for Q7 graphs by common color refinement and literal isometries."""
from collections import Counter, defaultdict
from itertools import combinations, permutations
from pathlib import Path
import hashlib
import sys


def slot(x, i):
    return 64*i + (x & ((1<<i)-1)) + ((x>>(i+1))<<i)


def bits(g):
    return tuple(tuple((g >> slot(x,i)) & 1 for i in range(7)) for x in range(128))


def relabel_test(a, b, ca, cb):
    """Check only axis permutations compatible with the image of one root."""
    frequency=Counter(ca)
    root=min(range(128), key=lambda x:(frequency[ca[x]],ca[x]))
    for target in range(128):
        if cb[target]!=ca[root]:
            continue
        possible=[{j for j in range(7) if a[root][i]==b[target][j]
                   and ca[root^(1<<i)]==cb[target^(1<<j)]} for i in range(7)]
        for perm in permutations(range(7)):
            if any(perm[i] not in possible[i] for i in range(7)):
                continue
            translate=[target]*128
            for t in range(1,128):
                low=t & -t
                translate[t]=translate[t^low] ^ (1<<perm[low.bit_length()-1])
            if all(a[x][i]==b[translate[x^root]][perm[i]] for x in range(128) for i in range(7)):
                return True
    return False


def main():
    data=Path(sys.argv[1]).read_bytes()
    graphs=[int(w,16) for w in data.splitlines()]
    assert len(graphs)==len(set(graphs)) and graphs
    flags=[bits(g) for g in graphs]
    face_hist=Counter()
    for g,a in zip(graphs,flags):
        assert g.bit_length()<=448 and g.bit_count()==304
        count=Counter(a[x][i]+a[x][j]+a[x^(1<<i)][j]+a[x^(1<<j)][i]
                      for i,j in combinations(range(7),2) for x in range(128)
                      if not x & ((1<<i)|(1<<j)))
        assert sum(count.values())==672 and not count[4]
        face_hist[count[0]]+=1
    colors=[[sum(row) for row in a] for a in flags]
    sizes=[]
    for _ in range(3):
        palette={}
        next_colors=[]
        for a,c in zip(flags,colors):
            updated=[]
            for x in range(128):
                signature=(c[x],tuple(sorted((a[x][i],c[x^(1<<i)]) for i in range(7))))
                updated.append(palette.setdefault(signature,len(palette)))
            next_colors.append(updated)
        colors=next_colors
        sizes.append(len({tuple(sorted(c)) for c in colors}))
    groups=defaultdict(list)
    for i,c in enumerate(colors):
        groups[tuple(sorted(c))].append(i)
    pairs=0
    for group in groups.values():
        for i,j in combinations(group,2):
            pairs+=1
            if relabel_test(flags[i],flags[j],colors[i],colors[j]):
                raise ValueError(f"equivalent input rows {i+1} and {j+1}")
    print("catalogue SHA-256",hashlib.sha256(data).hexdigest())
    print("distinct graphs under cube isometry",len(graphs))
    print("global color-refinement signature counts",sizes)
    print("unresolved pairs checked by literal cube maps",pairs)
    print("classes by number of empty faces",sorted(face_hist.items()))


if __name__=="__main__":
    main()
