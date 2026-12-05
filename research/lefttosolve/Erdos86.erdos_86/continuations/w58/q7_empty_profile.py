"""Integer certificates for the number of empty squares in a 304-edge Q7.

The LP solver proposes nonnegative covers. Every bound uses an integer
cover, whose inequalities are checked directly before use.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
from math import ceil, comb
from pathlib import Path
import gzip

import numpy as np
from scipy.optimize import linprog

from q6_span_witness import face_sizes, read_graph


def convolve(a, b):
    values = [-1] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            values[i + j] = max(values[i + j], x + y)
    return values


def repeated_bounds(values, count):
    result = [0]
    for _ in range(count):
        result = convolve(result, values)
    return result


def initial_bounds():
    bounds = {2: [1, 0, 0, 0], 3: [0] * 10}
    for mask in range(1 << 12):
        h = Counter(t for _, t in face_sizes(3, read_graph(3, mask)))
        if not h[4]:
            e = mask.bit_count()
            bounds[3][e] = max(bounds[3][e], h[0])
    for d, cap in ((4, 24), (5, 56), (6, 132)):
        horizontal = convolve(bounds[d - 1], bounds[d - 1])
        result = []
        for e in range(cap + 1):
            allowed = {r: horizontal[e-r] for r in range(max(0, e+1-len(horizontal)),
                                                          min(1 << (d-1), e) + 1)}
            partial = {0: 0}
            for _ in range(d):
                next_values = {}
                for total, score in partial.items():
                    for r, value in allowed.items():
                        if total+r <= e:
                            next_values[total+r] = max(next_values.get(total+r, -1), score+value)
                partial = next_values
            upper = partial[e] // (d-2)
            counted = (3 * comb(d, 2) * (1 << (d-2)) - (d-1) * e) // 3
            upper = min(upper, counted)
            if d == 4:
                upper = min(upper, 3 * ((24-e)//3))
            result.append(upper)
        bounds[d] = result
    bounds[5][54:] = [4, 1, 0]
    bounds[6][131:] = [2, 0]
    return bounds


def partitions(k, total, minimum=0):
    if k == 1:
        if total >= minimum:
            yield (total,)
        return
    for head in range(minimum, total//k + 1):
        for rest in partitions(k-1, total-head, head):
            yield (head,) + rest


class ProfileBounds:
    def __init__(self, base):
        self.scalar = initial_bounds()
        self.exact = {}
        self.sparse = {(6,131)}
        self.load_dense(base)

    def load_dense(self, base):
        five = base / "q5_dense_reps.txt"
        if five.exists():
            stream = five.open()
        else:
            stream = gzip.open(base / "q5_dense_reps.txt.gz", "rt")
        face_masks = []
        for i, j in combinations(range(5), 2):
            for x in range(32):
                if x & ((1 << i) | (1 << j)):
                    continue
                def slot(v, t):
                    return 16*t+(v & ((1 << t)-1))+((v >> (t+1)) << t)
                face_masks.append(sum(1 << slot(v, t) for v,t in
                                      ((x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j))))
        digest = sha256()
        with stream:
            for line in stream:
                digest.update(line.encode("ascii"))
                size, token, _ = line.split()
                mask = int(token, 16)
                profile = tuple(sorted(((mask >> (16*i)) & 0xffff).bit_count() for i in range(5)))
                count = sum(not (mask & face) for face in face_masks)
                table = self.exact.setdefault((5,int(size)), {})
                table[profile] = max(table.get(profile, 0), count)
        assert digest.hexdigest() == "26345db97a70e4b7dc99ed26a8ee852a5c83e5b7ebc4643275dc8a075d06dbb3"
        catalogue = (base / "q6_132_classes.txt").read_bytes()
        assert sha256(catalogue).hexdigest() == "3e20b661241f4a9c4c678656438149479e64aa797e36c674d0fc359ca3fb9bd0"
        for line in catalogue.decode("ascii").splitlines():
            if line and not line.startswith("#"):
                fields = line.split()
                p = tuple(sorted(map(int, fields[-6:])))
                self.exact.setdefault((6,132), {})[p] = 0
        # Every 131-edge graph with an empty face occurs up to isometry
        # among these marked starts. A missing profile contributes at most zero.
        tables = self.exact.setdefault((6,131), {})
        marked = (base / "q6_edit_results.txt").read_bytes()
        assert sha256(marked).hexdigest() == "10da1f450f25c7a866869b0c8896e3af9a06d87e1d079c67ea3af3a861cb7d96"
        for line in marked.decode("ascii").splitlines():
            token = line.split()[0]
            g = int(token,16)
            p = tuple(sorted(((g >> (32*i)) & 0xffffffff).bit_count() for i in range(6)))
            if p not in tables or tables[p] < 2:
                h = Counter(v for _,v in face_sizes(6,read_graph(6,g)))
                assert h[4] == 0 and 1 <= h[0] <= 2
                tables[p] = max(tables.get(p,0), h[0])

    @cache
    def placements(self, d, e):
        table = self.exact[d,e]
        return sorted(((value, placed) for profile, value in table.items()
                       for placed in set(permutations(profile))), reverse=True)

    @cache
    def two_facets(self, d, r):
        # r lists the summed directional counts of two d-cube facets.
        total = sum(r)
        cap = len(self.scalar[d])-1
        upper = -1
        for a in range((total+1)//2, min(total,cap)+1):
            b = total-a
            sa, sb = self.scalar[d][a], self.scalar[d][b]
            if sa+sb <= upper:
                continue
            ka, kb = (d,a), (d,b)
            if ka not in self.exact and kb not in self.exact:
                upper = max(upper, sa+sb)
                continue
            # The sparse table omits zero-empty profiles. A separate
            # upper bound covers every completion with such a child.
            if ka in self.sparse:
                upper = max(upper, sb)
            if kb in self.sparse:
                upper = max(upper, sa)
            if ka not in self.exact or (kb in self.exact and
                                        len(self.exact[kb]) < len(self.exact[ka])):
                ka,kb = kb,ka
                sa,sb = sb,sa
            for value, candidate in self.placements(*ka):
                if value+sb <= upper:
                    break
                other = tuple(sorted(x-y for x,y in zip(r,candidate)))
                if other[0]<0 or other[-1]>(1<<(d-1)):
                    continue
                other_value = self.exact[kb].get(other,-1) if kb in self.exact else sb
                if other_value>=0:
                    upper = max(upper,value+other_value)
        return upper

    def refine(self,d,e):
        cap=len(self.scalar[d-1])-1
        low=max(0,e-2*cap)
        pairs=list(combinations(range(d),2))
        sets=[s for k in range(2,d) for s in combinations(range(d),k)]
        incidence=[[int(i in s and j in s) for i,j in pairs] for s in sets]
        containing=[[t for t,row in enumerate(incidence) if row[j]] for j in range(len(pairs))]
        norms=np.array(incidence)
        limits={k:repeated_bounds(self.scalar[k],1<<(d-k)) for k in range(2,d)}
        table={}
        for residual in partitions(d,e-d*low):
            r=tuple(t+low for t in residual)
            if r[-1]>(1<<(d-1)): continue
            sizes=[sum(r[i] for i in s) for s in sets]
            if any(t>=len(limits[len(s)]) for s,t in zip(sets,sizes)): continue
            b=[limits[len(s)][t] for s,t in zip(sets,sizes)]
            for idx,s in enumerate(sets):
                if len(s)==d-1:
                    b[idx]=min(b[idx], self.two_facets(d-1,tuple(r[i] for i in s)))
            if min(b)<0: continue
            proposal=linprog(-np.ones(len(pairs)),A_ub=norms,b_ub=b,
                             bounds=(0,None),method="highs")
            if not proposal.success: raise RuntimeError("cover search failed")
            scale=100000
            y=[max(0,ceil(-float(v)*scale-1e-8)) for v in proposal.ineqlin.marginals]
            for j,ids in enumerate(containing):
                y[j]+=max(0,scale-sum(y[t] for t in ids))
            assert all(v>=0 for v in y) and all(sum(y[t] for t in ids)>=scale for ids in containing)
            table[r] = sum(weight*limit for weight,limit in zip(y,b)) // scale
            if d == 7 and r == (42, 42, 44, 44, 44, 44, 44):
                without_zero = tuple(range(1, 7))
                without_one = (0, 2, 3, 4, 5, 6)
                simple_cover = [b[sets.index(s)] for s in ((0,1), without_zero, without_one)]
                assert simple_cover == [4, 10, 10]
                print("two light axes: bounds on their common faces and opposite facets",
                      *simple_cover)
        if not table: raise RuntimeError("no direction profiles")
        self.exact[d,e]=table
        worst=max(table.values())
        if d in self.scalar: self.scalar[d][e]=min(self.scalar[d][e],worst)
        extreme=[r for r,v in table.items() if v==worst]
        print(f"Q{d} edges {e}: empty squares <= {worst}; profiles {len(table)};"
              f" profiles at the upper bound {len(extreme)}",flush=True)
        if d==7:
            print("highest profile bounds",sorted(table.items(),key=lambda p:-p[1])[:5])


if __name__ == "__main__":
    model=ProfileBounds(Path(__file__).parent)
    for d,sizes in ((5,(53,52,51)),(6,(130,129,128,127)),(7,(304,))):
        for e in sizes:
            model.refine(d,e)
