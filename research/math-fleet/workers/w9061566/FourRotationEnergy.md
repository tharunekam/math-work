# Four rational rotations exclude 56 summands under an ordered cap of seven

Let T be a 56-element subset of the integers of diameter at most 328. Then some integer has at least eight ordered representations as a sum of two elements of T. This includes subsets with holes anywhere in the interval. A larger set reduces to the 56-element case by taking a subset. This proof uses four two-dimensional unit vectors. Its lower energy bound is greater than 19197, compared with the upper bound 19184 under cap seven.

Let d_h count pairs a,a+h in T for 1≤h≤328. Then P=Σ d_h=56·55/2 and the additive energy E satisfies

    E = Σ_s R(s)² = 56² + 2Σ_h d_h².

The second equality counts the same quadruples by differences. The ordered count R(s) is odd exactly on 2T. For even r≤7, r²≤6r; for odd r≤7, r²≤6r+7. At the smallest and largest sums r=1, each saving 12. Summing under the cap gives E≤6·56²+7·56−24=19184.

For any positive integer q put z(q)=(q²−1+2qi)/(q²+1). The identity (q²−1)²+4q²=(q²+1)² gives |z(q)|=1. For every finite T the nonnegativity of a complex square gives

    0 ≤ |Σ_{a∈T} z(q)^a|² = 56 + 2Σ_{h=1}^{328} Re(z(q)^h)d_h.

Take q in (140,60,39,28), respectively, with weights λ=(4,8/5,9/10,4/5). Define w_h=21/2+Σ_q λ_q Re(z(q)^h) and J_h=max(0,⌊(w_h+1)/2⌋). The concave quadratic j↦w_h j−j² attains its maximum over nonnegative integers at J_h. In particular

    d_h² ≥ w_h d_h − (w_h J_h−J_h²).

The four weights are nonnegative. Combining the four complex-square inequalities and Σ d_h=P gives

    E ≥ 56² + 21P − 56 Σ_q λ_q − 2Σ_{h=1}^{328}(w_h J_h−J_h²).

The right-hand side lies strictly between 19197 and 19198. To evaluate it exactly, put U=(Π_q(q²+1))^328, and start each vector at (U,0). After step h its coordinates are precisely U times the real and imaginary parts of z(q)^h. The denominator (q²+1)^h divides U for h≤328, which proves the assertion by induction and keeps every coordinate integral. The variable w in the checker equals 10U w_h. The companion script verifies the nearest-integer choice and the final inequalities using integer arithmetic. This contradicts E≤19184.

## Lower diameters for the two remaining cardinalities

The same four-vector argument gives the following strict contradictions by changing the diameter bound D, the rotations and the offset. The fifth column is the lower bound rounded down to an integer. Every inequality in the table can be checked in the single script below.

| Cardinality | Diameter at most | Rotation parameters | Offset | Floor of lower energy bound | Upper energy bound |
|---:|---:|---|---:|---:|---:|
| 50 | 259 | 111, 47, 31, 22 | 211/20 | 15333 | 15326 |
| 51 | 270 | 115, 49, 32, 23 | 212/20 | 15951 | 15939 |
| 52 | 281 | 120, 51, 33, 24 | 212/20 | 16586 | 16564 |
| 53 | 292 | 125, 53, 35, 25 | 212/20 | 17234 | 17201 |
| 54 | 304 | 130, 56, 36, 26 | 211/20 | 17871 | 17850 |
| 55 | 316 | 135, 58, 38, 27 | 212/20 | 18515 | 18511 |
| 56 | 328 | 140, 60, 39, 28 | 212/20 | 19198 | 19184 |

Thus 54 summands require diameter at least 305, and 55 require diameter at least 317. The statement applies to every subset of the chosen summands. In particular a 55-element candidate also has diameter at least 305 after removing either endpoint. The remaining finite target requires more than these diameter exclusions.

## Exact verifier

```python
"""Exact span obstructions for sets with ordered representation cap seven."""
from math import prod

COEFFICIENTS = (80,32,18,16)
# size, diameter, rational-rotation parameters, 20 times the offset
CASES = [
    (50,259,(111,47,31,22),211),
    (51,270,(115,49,32,23),212),
    (52,281,(120,51,33,24),212),
    (53,292,(125,53,35,25),212),
    (54,304,(130,56,36,26),211),
    (55,316,(135,58,38,27),212),
    (56,328,(140,60,39,28),212),
    (56,328,(140,60,39,28),210),
]

def certificate(size, diameter, qs, offset):
    unit = prod(q*q+1 for q in qs)**diameter
    scale = 20*unit
    vectors = [(unit,0) for q in qs]
    penalty = 0
    for h in range(1,diameter+1):
        updated = []
        for q,(x,y) in zip(qs,vectors):
            a,b,d = q*q-1,2*q,q*q+1
            xh,rx = divmod(a*x-b*y,d)
            yh,ry = divmod(b*x+a*y,d)
            assert rx == ry == 0
            updated.append((xh,yh))
        vectors = updated
        w = offset*unit + sum(lam*x for lam,(x,y) in zip(COEFFICIENTS,vectors))
        j = max(0,(w+scale)//(2*scale))
        assert (2*j-1)*scale <= w <= (2*j+1)*scale
        penalty += w*j-scale*j*j
    lower = size**2*scale + offset*unit*size*(size-1) - sum(COEFFICIENTS)*unit*size - 2*penalty
    upper = 6*size**2+7*size-24
    assert lower > upper*scale
    return lower*10**6//scale, upper

if __name__ == "__main__":
    for size,diameter,qs,offset in CASES:
        lower,upper = certificate(size,diameter,qs,offset)
        print(size, diameter, lower, upper)
```
