"""Enumerate all induced embeddings of the registered graph in six Vega graphs."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def vega(k):
    n = 3*k - 1
    neighbors = [set() for _ in range(n+8)]
    for i in range(n+8):
        for j in range(i+1,n+8):
            if j<n:
                edge = k <= j-i <= 2*k-1
            elif i<n:
                color = 0 if i<k else 1 if i<2*k else 2
                edge = j-n<6 and (j-n)%3 == color
            else:
                a,b=i-n,j-n
                if b<6:
                    edge = b-a in (1,5)
                elif b==6:
                    edge = a in (0,2,4)
                else:
                    edge = a in (1,3,5,6)
            if edge:
                neighbors[i].add(j)
                neighbors[j].add(i)
    return neighbors

def embeddings(source,target):
    initial = [{j for j,ns in enumerate(target)
                if len(ss)<=len(ns) and len(source)-len(ss)<=len(target)-len(ns)}
               for ss in source]
    def extend(mapping,remaining):
        if not remaining:
            yield tuple(mapping[i] for i in range(len(source)))
            return
        i = min(remaining,key=lambda p:(len(remaining[p]),p))
        for j in sorted(remaining[i]):
            later = {p:{q for q in options if q!=j and ((p in source[i])==(q in target[j]))}
                     for p,options in remaining.items() if p!=i}
            if all(later.values()):
                yield from extend({**mapping,i:j},later)
    yield from extend({},dict(enumerate(initial)))

def main():
    source=vega(3)
    reference=json.loads((HERE.parent/"graph-audit.json").read_text())
    edges=[[i,j] for i,row in enumerate(source) for j in sorted(row) if i<j]
    assert edges==reference["edges"]
    pairs=[(i,j) for i,row in enumerate(source) for j in range(16) if j!=i and j not in row]
    assert len(pairs)==158
    for i,j in pairs:
        assert source[i]&source[j]
        assert any(b in source[a] for a in source[i] for b in source[j])
    records=json.loads((HERE/"embedding-counts.json").read_text())
    for row in records:
        target=vega(row["index"])
        intersection=set(range(len(target)))
        count=0
        for value in embeddings(source,target):
            count+=1
            intersection.intersection_update(value)
        assert count==row["embeddings"]
        assert sorted(intersection)==row["used_by_every_placement"]
        assert sorted(set(range(len(target)))-intersection)==row["nonempty_deletion_targets"]
        p=row["example_embedding"]
        assert len(set(p))==len(source)
        assert all((j in source[i])==(p[j] in target[p[i]]) for i in range(16) for j in range(16))
        print(row["vertices"],count,sorted(intersection))

if __name__=="__main__":
    main()
