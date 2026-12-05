# Any odd prime versus two

The exchange proof in SIMULTANEOUS-BASES-36.md works with any prescribed odd prime p if the input matrix has the same ranks over F2 and Fp. A set of columns independent modulo p is rationally independent, so the lower bound needed for U∪{c} is the minimum size of a nonempty binary-even family with rationally independent oriented boundaries. This minimum is precisely 15. The alternate `--rational` mode of `least_ternary_independent_cycle.py` at 409d7ed4b07bbb3023cc52885910b46c9ce38bcc verifies the lower bound with fraction-free integer Gaussian elimination, dividing by the gcd after each elimination. The generation, minimum degree, and inverse subdivision proof carry over verbatim to rational dependence. The two field computations and the two rational computations independently gave the same four visit/rejection/terminal summaries at bounds 14 and 15.

For p≥5 one can extend the common-basis guarantee to **rank 38**. In the selected binary basis, a p-dependence has a closed and binary-independent support T. At size≤22 the core census excludes it. The six closed isomorphism classes at size 23 have top boundary Smith diagonal either all ones or ending in a single three. At size 24 a closed binary-independent family cannot contain a closed 23-subfamily, as proved in PRIMITIVE-THROUGH-24.md. For its remaining 47 isomorphism classes, we computed the full integral Smith diagonal of the actual triangle-by-tetrahedron signed matrix in the published `cores24.jsonl` at 8487946be4e1d82a26e7d84d67753fc435add9c1. Twenty-two have all ones and twenty-five end in a single three, with every previous nonzero invariant equal to one. Consequently |T|≥25 for every p≥5. Since |U|≥14 and U∩T is empty, a failure requires rank at least 39.

These statements supply a basis common to two specified coefficient fields at a time. Different choices of p may use different bases.

## Independent integer replay of the 24-cell Smith invariants

Run in the census directory on the checked-in data.

```python
import json
from collections import Counter
from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

counts = Counter()
with open("cores24.jsonl") as records:
    for line in records:
        columns = []
        for t in json.loads(line)["top_simplices"]:
            vertices = [i for i in range(t.bit_length()) if t >> i & 1]
            columns.append({t ^ (1 << i): (-1)**j for j, i in enumerate(vertices)})
        rows = sorted(set().union(*columns))
        matrix = Matrix([[c.get(r, 0) for c in columns] for r in rows])
        diagonal = smith_normal_form(matrix, domain=ZZ).diagonal()
        counts[tuple(abs(int(d)) for d in diagonal if abs(d) != 1)] += 1
assert counts == {(): 22, (3,): 25}
```
