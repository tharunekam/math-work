"""Compare the 208-square with the physical census and enumerate exact complementary boards."""
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("physical_square_inputs",HERE.parent/"global-two-square-prefix"/"inputs.py")
corpus = importlib.util.module_from_spec(spec)
spec.loader.exec_module(corpus)

def labels(mask):
    return [i+1 for i in range(mask.bit_length()) if mask & (1<<i)]

def squared_area(mask):
    return sum(k*(k+1) for k in labels(mask))

def exact_cover(required, pool):
    n = required.bit_length()
    by_label = [[] for _ in range(n)]
    for m in pool:
        if m & required == m:
            for k in labels(m):
                by_label[k-1].append(m)
    memo = set()
    def search(left):
        if not left: return []
        if left in memo: return None
        options = None
        for k in labels(left):
            moves = [m for m in by_label[k-1] if m & left == m]
            if not moves:
                memo.add(left)
                return None
            if options is None or len(moves)<len(options): options=moves
        for m in options:
            remainder = search(left^m)
            if remainder is not None: return [m,*remainder]
        memo.add(left)
        return None
    return search(required)

def main():
    from math import isqrt
    anchor = json.loads((HERE/"positive-square-208.json").read_text())
    fixed = int(anchor["rawMask"],16)
    first_n = max(labels(fixed))
    masks,_ = corpus.read_square_masks()
    assert len(masks)==1452589 and fixed not in masks
    compatible = {}
    for m in masks:
        if m.bit_length()>160 or m&fixed: continue
        area = squared_area(m)
        side = isqrt(area)
        assert side*side==area
        compatible[m]=side
    assert len(compatible)==859
    whole_solutions=[]
    residuals=set()
    triples=[]
    for n in range(first_n,161):
        required = ((1<<n)-1)^fixed
        whole = exact_cover(required,compatible)
        if whole is not None:
            whole_solutions.append([n,[hex(m) for m in whole]])
        area=n*(n+1)*(n+2)//3-anchor["side"]**2
        for b in range(2,isqrt(area//2)+1,2):
            c=isqrt(area-b*b)
            if c%2 or b*b+c*c!=area: continue
            triples.append((n,b,c))
            for s,t in [(b,c),(c,b)]:
                for m,side in compatible.items():
                    if side!=s or m&required!=m: continue
                    rest=required^m
                    if rest.bit_length()+1<=t:
                        residuals.add((n,s,t,format(m,"x"),format(rest,"x"),rest.bit_count()))
    rows=sorted(residuals,key=lambda row:(row[5],row[0],row[1],row[3]))
    assert len(triples)==33 and len(rows)==25
    assert not whole_solutions
    print(json.dumps({"distinctPhysicalMasks":len(masks),"compatible":len(compatible),"threeSquareAreas":triples,
                      "fixedPairResiduals":rows,"completeCatalogueCovers":whole_solutions},indent=2))

if __name__ == "__main__":
    main()
