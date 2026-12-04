"""Exact Hankel determinants needed for the small spans in the sparse proof."""

from hashlib import sha256
import json
from pathlib import Path
from decoders import language


def determinant(a):
    a = [r.copy() for r in a]
    den = sign = 1
    n = len(a)
    for i in range(n-1):
        p = next((j for j in range(i,n) if a[j][i]),None)
        if p is None:
            return 0
        if p != i:
            a[i],a[p] = a[p],a[i]
            sign = -sign
        pivot = a[i][i]
        for r in range(i+1,n):
            v=a[r][i]
            for c in range(i+1,n):
                num=a[r][c]*pivot-v*a[i][c]
                val,rem=divmod(num,den)
                if rem:
                    raise ArithmeticError("Bareiss division was not exact")
                a[r][c]=val
        den=pivot
    return a[-1][-1]*sign


if __name__ == "__main__":
    assert determinant([[0,2],[3,0]]) == -6
    assert determinant([[1,2],[2,4]]) == 0
    by_order=[]
    for n in range(1,25):
        h=sha256()
        words=sorted(language(2*n-1))
        for w in words:
            v=list(map(int,w))
            det=determinant([v[i:i+n] for i in range(n)])
            if not det:
                raise ValueError(f"Singular span {n}: {w}")
            h.update(f"{w} {det}\n".encode())
        by_order.append({"n":n,"distinct_factors":len(words),"word_det_sha256":h.hexdigest()})
    out={"method":"exact fraction-free elimination on every legal factor","orders":by_order,
         "total_determinants":sum(row["distinct_factors"] for row in by_order)}
    Path(__file__).with_name("small-spans-receipt.json").write_text(json.dumps(out,indent=2)+"\n")
    print("exact nonzero determinants",out["total_determinants"])
