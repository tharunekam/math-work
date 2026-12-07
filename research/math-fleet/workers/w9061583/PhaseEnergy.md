# A phase-sensitive obstruction for 54 or more summands in the low block

Let \(T\subseteq\{0,\ldots,328\}\). Suppose every integer in \([0,328]\) is the sum of two elements of \(T\). If \(k=|T|\ge54\), there is an integer in \([0,656]\) with at least eight ordered representations by \(T\).

For the canonical Erdős 28 H4 leaf, take \(T=S\cap[0,328]\). A representation of an integer at most 328 by nonnegative elements of \(S\) already uses elements of \(T\). Every representation by \(T\) also belongs to \(S\). Thus the conclusion supplies the required target at most 657. The theorem uses all of the low block so that coverage through 328 is preserved.

## Two ways of counting the energy

Write \(D=328\), \(R_s=\#\{(a,b)\in T^2:a+b=s\}\), \(d_h=\#\{a:a,a+h\in T\}\) for \(1\le h\le D\), and \(F(z)=\sum_{a\in T}z^a\). Counting ordered additive quadruples by sums and then by differences gives
\[
 E=\sum_{s=0}^{2D}R_s^2=k^2+2\sum_{h=1}^D d_h^2,
 \quad \sum_hd_h=k(k-1)/2,\quad \sum_s R_s=k^2.
\]
The parity of \(R_s\) is odd precisely when \(s=2a\) for \(a\in T\), so \(\sum_s(R_s\bmod2)=k\).

Assume for contradiction all counts are at most seven. For \(0\le r\le7\) put \(\ell(r)=6r+7(r\bmod2)-r^2\). Then
\[
 E=6k^2+7k-\sum_s\ell(R_s).
\tag{1}
\]
Both zero and one belong to \(T\) by coverage. At \(s=0,1\) we therefore have \(R_s=1,2\) respectively, and \(R_2\) is odd. At odd \(s\) require even \(r\). Require \(r\ge1\) for \(s\le D\) and impose \(r\le\min(7,s+1,2D+1-s)\), the last two bounds counting possible first summands. These conditions define the allowed finite set \(I_s\). In particular \(I_{656}=\{0,1\}\), allowing sets whose largest element is smaller than 328.

## The phase-sensitive lower bound

Use the following integer table with common denominator 1000 for \(\lambda,\alpha,\beta\).

| \(q\) | \(1000\lambda\) | \(1000\alpha\) | \(1000\beta\) | \(10^6(\lambda^2-\alpha^2-\beta^2)\) |
|---:|---:|---:|---:|---:|
| 130 | 4690 | −687 | 4638 | 13087 |
| 59 | 2922 | −728 | 2827 | 16171 |
| 39 | 1618 | 652 | 1467 | 40731 |
| 28 | 802 | 43 | 799 | 2954 |
| 22 | 597 | 21 | 568 | 33344 |
| 18 | 345 | −178 | 293 | 1492 |
| 15 | 107 | −82 | −64 | 629 |
| 11 | 14 | −4 | 11 | 59 |

For each row put \(z_q=(q^2-1+2qi)/(q^2+1)\). Its modulus is one. Put \(t=10190/1000\), \(v=2877/1000\), \(g=-3774/1000\), and
\[
 w_h=t+\sum_q\lambda_q\operatorname{Re}(z_q^h),\quad
 j_h=\left\lfloor(w_h+1)/2\right\rfloor,\quad
 P=\sum_h(w_hj_h-j_h^2).
\]
For every integer \(d\), \(d^2\ge w_hd-(w_hj_h-j_h^2)\). In fact the bracket \(2j_h-1\le w_h\le2j_h+1\) makes \(j_h\) a maximizer of \(w_hj-j^2\) on the integers, including at a tie. Using \(|F(z_q)|^2=k+2\sum_hd_h\operatorname{Re}(z_q^h)\), summation yields
\[
 E\ge B(k)+\sum_q\lambda_q|F(z_q)|^2,\qquad
 B(k)=k^2+t k(k-1)-k\sum_q\lambda_q-2P.
\]
By the table, \(\sqrt{\alpha_q^2+\beta_q^2}\le\lambda_q\). Thus \(\lambda_q|F(z_q)|^2\ge\operatorname{Re}((\alpha_q-i\beta_q)F(z_q)^2)\). Expanding the square, define \(L_s=\sum_q[\alpha_q\operatorname{Re}(z_q^s)+\beta_q\operatorname{Im}(z_q^s)]\). This gives \(E\ge B(k)+\sum_s L_sR_s\).

Subtracting (1), using the two exact totals for counts and parities, and minimizing separately over \(I_s\), any feasible set must satisfy \(M(k)\le0\), where
\[
 M(k)=B(k)-(6k^2+7k)+vk^2+gk+
 \sum_{s=0}^{656}\min_{r\in I_s}
 \left[\ell(r)+(L_s-v)r-g(r\bmod 2)\right].
\tag{2}
\]

## Exact evaluation and all larger cardinalities

The standalone verifier uses \(U=(\prod_q(q^2+1))^{656}\). At step \(s\) a pair of integers is exactly \((U\operatorname{Re}(z_q^s),U\operatorname{Im}(z_q^s))\): multiply the pair by \((q^2-1)+2qi\) and divide by \(q^2+1\). Every division is checked for zero remainder. Each calculated weight is an integer in units of \(1/(1000U)\), and all 328 nearest-integer brackets and 657 pointwise minima are evaluated at that scale. Flooring the scaled result only at the end gives
\[
 83.915827\le M(54)<83.915828.
\]
The sets \(I_s\), the penalty \(P\), and all row minima are independent of \(k\). In (2), the quadratic and linear coefficients of \(M\) are \(8067/1000\) and \(-32059/1000\), respectively. Consequently
\[
 M(k)-M(54)=\frac{(k-54)(8067(k+54)-32059)}{1000}\ge0\qquad(k\ge54).
\]
At \(k=54\) the second factor in the numerator is already 839177. This contradicts \(M(k)\le0\) throughout the asserted range.

An independent four-rotation case at \(k=55\) gives margin at least 506.615504 with the same site restrictions. Keeping just coverage and parity gives margin at least 373.703725. Both comparisons are reproduced by the same exact-arithmetic script.

The 2006 enumeration by Borwein, Choi and Chu had already established maximum length 41 at cap seven for the covered-prefix polynomial class. The argument above obtains this particular obstruction by evaluating a finite table of inequalities. [Borwein, Choi and Chu, Table 3](https://www.sfu.ca/~schoia/paper/erdos.pdf)

## Independent integer replay

```python
"""Exact phase-sensitive additive-energy certificate for a covered low block.

The set is contained in {0,...,D}, has k elements, covers every sum through D,
and is assumed to have at most seven ordered representations of every sum.
All coefficients in a case are integers in units of 1/coefficient_scale.
"""

import json
from dataclasses import dataclass
from math import prod


@dataclass(frozen=True)
class Case:
    k: int
    diameter: int
    coefficient_scale: int
    rotations: tuple[int, ...]
    multipliers: tuple[int, ...]
    offset: int
    alpha: tuple[int, ...]
    beta: tuple[int, ...]
    sum_multiplier: int
    parity_multiplier: int


CASE_54 = Case(54, 328, 1000, (130, 59, 39, 28, 22, 18, 15, 11),
               (4690, 2922, 1618, 802, 597, 345, 107, 14), 10190,
               (-687, -728, 652, 43, 21, -178, -82, -4),
               (4638, 2827, 1467, 799, 568, 293, -64, 11), 2877, -3774)

CASE_55 = Case(55, 328, 10000, (140, 60, 39, 28), (40000, 16000, 9000, 8000),
               101500, (7617, -3771, 2901, -798), (39268, 15549, 8315, 5462),
               26137, -40576)


def allowed_counts(index, diameter, endpoints):
    first = 1 if index <= diameter else 0
    last = min(7, index+1, 2*diameter+1-index) if endpoints else 7
    for r in range(first, last+1):
        if index % 2 == 1 and r % 2 == 1:
            continue
        if endpoints:
            if index == 0 and r != 1:
                continue
            if index == 1 and r != 2:
                continue
            if index == 2 and r % 2 == 0:
                continue
        yield r


def verify(case, endpoints=True):
    k, diameter = case.k, case.diameter
    unit = prod(q*q + 1 for q in case.rotations)**(2*diameter)
    scale = case.coefficient_scale * unit
    x = [unit] * len(case.rotations)
    y = [0] * len(x)
    norm_slack = [m*m-a*a-b*b for m, a, b in
                  zip(case.multipliers, case.alpha, case.beta, strict=True)]
    assert min(case.multipliers) >= 0 and min(norm_slack) >= 0
    assert len(case.rotations) == len(case.multipliers)
    penalty = 0
    minimum_sum = 0
    for h in range(2*diameter + 1):
        if h:
            for i, q in enumerate(case.rotations):
                a, b, denominator = q*q-1, 2*q, q*q+1
                nx, rx = divmod(a*x[i]-b*y[i], denominator)
                ny, ry = divmod(b*x[i]+a*y[i], denominator)
                assert rx == 0 and ry == 0
                x[i], y[i] = nx, ny

        if 1 <= h <= diameter:
            weight = case.offset*unit + sum(m*cx for m, cx in zip(case.multipliers, x))
            center = (weight + scale)//(2*scale)
            assert (2*center-1)*scale <= weight <= (2*center+1)*scale
            penalty += weight*center - scale*center*center

        phase = sum(a*cx + b*cy for a, b, cx, cy in zip(case.alpha, case.beta, x, y))
        def term(r):
            parity = r % 2
            loss = 6*r + 7*parity - r*r
            return (scale*loss + (phase-case.sum_multiplier*unit)*r
                    - case.parity_multiplier*unit*parity)
        minimum_sum += min(term(r) for r in allowed_counts(h, diameter, endpoints))

    base = (scale*k*k + case.offset*unit*k*(k-1)
            - sum(case.multipliers)*unit*k - 2*penalty)
    margin = (base + minimum_sum + case.sum_multiplier*unit*k*k
              + case.parity_multiplier*unit*k - scale*(6*k*k+7*k))
    assert margin > 0
    return {
        "k": k,
        "diameter": diameter,
        "uses_endpoint_restrictions": endpoints,
        "phase_norm_slacks": norm_slack,
        "common_unit_bits": unit.bit_length(),
        "number_of_difference_rows": diameter,
        "number_of_sum_rows": 2*diameter + 1,
        "base_times_million_floor": (10**6*base)//scale,
        "margin_times_million_floor": (10**6*margin)//scale,
        "strictly_positive_margin": True,
    }


if __name__ == "__main__":
    results = [verify(CASE_54), verify(CASE_55), verify(CASE_55, endpoints=False)]
    assert [result["margin_times_million_floor"] for result in results] == [
        83915827, 506615504, 373703725,
    ]
    print(json.dumps(results, indent=2))
```
