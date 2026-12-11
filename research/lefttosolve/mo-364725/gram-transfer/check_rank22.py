#!/usr/bin/env python3
"""Exact cut arithmetic, conditional on the physical and coding lemmas in RANK-TWENTY-TWO.md."""
def cuts(r):
    out = []
    for u in range(r+1):
        for v in range(r+1):
            w = u+v-r
            # w=0,1 excluded directly by exactness and unit transfer entries.
            if w < 2:
                continue
            for a in range(w.bit_length(),w+1):
                for z in range(2,w+1):
                    if a+z >= w:
                        continue
                    if 4**w * 2**(2*(w-a)) * 3**(2*(w-z)) > (w+1)**(w+1):
                        continue
                    bmin = max(8,a,10 if u>=21 else 9 if u>=18 else 0)
                    cmin = max(10,z,12 if v>=21 else 0)
                    for b in range(bmin,u-z):
                        for c in range(cmin,min(v-a-1,r-b-1)+1):
                            if u-b <= w-a and v-c <= w-z:
                                out.append((u,v,w,a,z,b,c))
    return out
for r in range(23):
    assert cuts(r)==[], (r,cuts(r))
assert len(cuts(23))==10
print("PASS: all ranks 0--22 excluded; 10 necessary tuples at rank 23")
print(cuts(23))
