# Finite integer insertion census for cubic Bose–Chowla sets

The explicit 43-mark set in [0,79505] remains impossible to enlarge by an outside label after any four old labels are deleted. For every one of the 79,463 outside integers, five distinct surviving labels witness the integer equality

$$
y+b_1+b_2=a_1+a_2+a_3.
$$

In fact every outside target has five such witnesses with pairwise disjoint five-label supports. Two greedy traversals find a five-witness family at 78,060 targets. Exhaustive disjoint-support search finds one at each of the remaining 1,403. Consequently every four-for-five exchange on this representative fails. The computation concerns this particular set and interval.

## Exact counts

Here $M=q^3-1$. A hole is a target in the interval outside the original set without a five-distinct-label witness. An insertion is a target that passes the full integer $B_3$ test, including repeated summands. The single-deletion columns give the range over all deleted labels. The union counts distinct outside targets exposed by at least one deletion.

| $q$ | Outside targets | Intact holes | Intact insertions | Holes after one deletion | Union of holes | Insertions after one deletion |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 335 | 234 | 6 | 295–313 | 335 | 52–154 |
| 11 | 1,319 | 142 | 0 | 325–512 | 1,050 | 4–36 |
| 19 | 6,839 | 0 | 0 | 0–4 | 23 | 0 |
| 31 | 29,759 | 0 | 0 | 0 | 0 | 0 |
| 43 | 79,463 | 0 | 0 | 0 | 0 | 0 |

The erased label itself lies outside the fixed target set in the table. Including it as a target adds one hole and one insertion for each individual deletion, since restoring it recovers $A$.

## Reproduction

Run from the worker directory with standard Python 3.10 or later.

```sh
python turnpike/verify_bose_insertions.py
```

Over the field of $q$ elements, take the lexicographically first positive pair $(a,b)$ for which $T^3+aT+b$ has no root. The program selects the lexicographically first primitive generator $g$ in constant-to-quadratic coefficient order and takes the ordinary representatives of the discrete logs of $T+t$ over all base-field elements $t$. At $q=43$ the polynomial is $T^3+T+3$ and $g=2T^2$. At each prime, the program verifies that every three-term sum with repetitions is distinct modulo $M$ up to permutation.

The program computes the support of the coefficient of $s^3t^2$ in the product of $1+sX^a+tX^{M-1-a}$ over the old labels $a$. A target $y$ has a witness precisely when exponent $y+2(M-1)$ occurs. At $q=7,11$, independent enumeration of every five-element subset checks the full support before and after each deletion. For every hole, the program directly counts distinct triple sums after insertion.

For the four-deletion test, a table maps each sum of three distinct old labels to their support. Each pair sum plus $y$ locates its unique possible positive triple. Disjointness removes cross-side repetitions. Five pairwise disjoint supports certify resistance to any four deletions. If the packing search fails, an exhaustive hitting-set search branches on the five labels of a remaining support and checks whether any four old labels meet every support.
