"""Check an explicit nondecreasing path of vertex-star changes in Q8."""
from collections import Counter
from pathlib import Path


def cube_edges():
    return [(x,x^(1<<i)) for i in range(8) for x in range(256) if not x & (1<<i)]


def main():
    inp=Path(__file__).with_name("q8_680_to_682_path.txt")
    masks=[int(w,16) for w in inp.read_text().splitlines()]
    edges=cube_edges()
    assert len(set(edges))==1024
    faces=[{tuple(sorted((x,x^(1<<i)))),tuple(sorted((x,x^(1<<j)))),
            tuple(sorted((x^(1<<i),x^(1<<i)^(1<<j)))),
            tuple(sorted((x^(1<<j),x^(1<<i)^(1<<j))))}
           for i in range(8) for j in range(i) for x in range(256) if not x&((1<<i)|(1<<j))]
    assert len(faces)==1792
    path=[{e for i,e in enumerate(edges) if (g>>i)&1} for g in masks]
    assert all(0<=g<1<<1024 for g in masks)
    for g in path:
        assert all(not f<=g for f in faces)
    assert len(path[0])==680 and len(path[-1])==682
    changes=Counter()
    for a,b in zip(path,path[1:]):
        diff=a^b
        assert diff and len(a)<=len(b)
        common=set.intersection(*(set(e) for e in diff))
        assert common
        changes[len(b)-len(a)]+=1
    print("path graphs",len(path),"changes by edge-count gain",sorted(changes.items()))
    print("final square counts",sorted(Counter(len(path[-1]&f) for f in faces).items()))
    # The released start is serialized by its endpoints. Its 12-character
    # source identifier and full mask appear in the associated data note.
    print("initial mask",f"{masks[0]:0256x}")
    print("final mask",f"{masks[-1]:0256x}")


if __name__=="__main__":
    main()
