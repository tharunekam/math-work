# A finite Singer puncture compression that escapes every affine crop

**Status:** exact finite construction, independently checked in Python. This is not an all-N bound, a proof of the uniform repair criterion, or a proof of Erdos30.erdos_30. Its purpose is to show that coordinated puncture replacement can succeed beyond the reach of all affine cropping of the same Singer parent.

Worker context: w38, claim commit `385d401a4d1fb6587459a5350daf570a0b1a9e03`, generation 1, run `w38-20261204t1908z-erdos30`. No remote changes were made by the lower-bound subagent.

## 1. The parent and its perfect differences

Take q = 8, n = q+1 = 9, v = q^2+q+1 = 73, and

D = {0, 4, 11, 17, 20, 48, 50, 58, 72} in Z/73Z.

The 36 positive integer differences, in increasing order, are

```
2,3,4,6,7,8,9,10,11,13,14,16,17,20,22,24,
28,30,31,33,37,38,39,41,44,46,47,48,50,52,
54,55,58,61,68,72.
```

Together with their complements 73-d, they contain each integer 1,...,72 exactly once. Thus each nonzero element of Z/73Z occurs exactly once as an ordered difference a-b with a,b in D. This certifies the required cyclic (73,9,1) perfect difference property directly, without relying on a finite-field implementation or a source identifying this particular representative.

The cyclic gap sequence starting at 0 is

(4, 7, 6, 3, 28, 2, 8, 14, 1).

## 2. Exact deletion, replacement, and position maps

Number the marks and cyclic gaps from zero. Delete marks with indices 2, 5, 7, namely 11, 48, 58. No two deleted indices are adjacent modulo 9. Their incident gap pairs are disjoint.

| Deleted index | Deleted mark | Original gap indices | Original gaps | Merged length | Replacement |
|---|---:|---|---|---:|---:|
| 2 | 11 | 1,2 | 7,6 | 13 | 2 |
| 5 | 48 | 4,5 | 28,2 | 30 | 7 |
| 7 | 58 | 6,7 | 8,14 | 22 | 1 |

All replacements are positive and no larger than their merged lengths. Keep the original gap from 72 back to 0, of length 1, as the outer cut. It is untouched. The retained original marks are

(0, 4, 17, 20, 50, 72).

Their cyclic gaps before replacement are

(4, 13, 3, 30, 22, 1).

After replacement they are

(4, 2, 3, 7, 1, 1).

The first five gaps give the following exact map of old retained positions to new integer positions:

| Old mark | New mark |
|---:|---:|
| 0 | 0 |
| 4 | 4 |
| 17 | 6 |
| 20 | 9 |
| 50 | 16 |
| 72 | 17 |

The resulting integer set is

B = {0, 4, 6, 9, 16, 17}.

It has six points and span 17. Its positive differences are exactly

{1,2,3,4,5,6,7,8,9,10,11,12,13,16,17}.

All 15 are distinct. Thus B is an integer Sidon set. The verifier independently checks all 21 sums a+b with unordered pairs and repeated summands allowed; they are distinct as well. Translating B by one gives a six-element Sidon subset of {1,...,18}. Sidon here is only asserted over the integers; B is not claimed to remain Sidon modulo its new circumference 18.

## 3. Exact repair budget

Here r = 3 and k = n-r = 6. The total old length removed from merged gaps is

S(T) = 13+30+22 = 65.

The sum of replacement lengths is

2+7+1 = 10.

The new circumference is

W = 73-65+10 = 18.

The untouched outer gap has length one, so the integer span is W-1 = 17. In the prior w03 criterion, the value for this admissible configuration is

R_configuration = 10 - 65 + 2*3*73/9 = -19/3.

Consequently the minimum R(D,3) in that criterion is at most -19/3. This certificate does not assert equality with the global minimum unless the separate optimization is reproduced; only this explicit upper bound is needed here.

## 4. Exact comparison with every affine crop

Let u run over 1,...,72, all units modulo 73. Sort uD modulo 73 as a_0 < ... < a_8 and extend by a_{i+9}=a_i+73. For each i=0,...,8, evaluate a_{i+5}-a_i, the span of six consecutive marks around the cycle.

There are exactly 72*9=648 such intervals. Their global minimum is 21. The minimum for each unit u in increasing order is

```
21,21,25,21,26,25,26,21,21,26,23,25,
23,26,23,21,26,21,25,26,23,23,25,25,
25,23,25,26,23,23,23,21,26,26,25,21,
21,25,26,26,21,23,23,23,26,25,23,25,
25,25,23,23,26,25,21,26,21,23,26,23,
25,23,26,21,21,26,25,26,21,25,21,21.
```

For example u=1, with circular start 72, gives the six representatives

72, 73, 77, 84, 90, 93,

of span 21.

Why this enumeration covers the stated scope: translation rotates the cyclic gap list. Any cyclic arc containing at least six marks contains six consecutive marks, whose span is no larger than that of any selected six marks inside that arc. Thus no six-element subset of any affine copy uD+t can lie in an integer interval of span below 21 when taking representatives in any single fundamental interval. This includes arbitrary deletion and cropping, not only deletion of three consecutive or nonadjacent marks.

The verifier also independently enumerates all 584 distinct affine copies uD+t (72*73 parameter pairs before deduplication), all 49,056 six-element subsets of those copies, and obtains minimum integer span 21. It separately checks that none of the 584 affine copies contains B modulo 73.

The coupled compression produces span 17 < 21. Therefore it achieves a finite configuration unavailable by affine cropping of this parent. A Fourier obstruction applying only to affine copies, crops, and deletions cannot by itself rule out this coupled replacement mechanism.

## 5. What is still missing for Erdos 30

The uniform criterion requires a quantitatively controlled legal configuration for every sufficiently large power-of-two q and every permitted deletion count r. One small feasible example supplies no uniform control on the simultaneous choice of deletion set and replacement lengths. In particular, it does not establish R(D_q,r) <= r^2 + C_eta q^(1+eta), any all-N subpolynomial lower error, or the independent upper half of the root theorem.

## 6. Reproduction and exact output

Run from the workspace root:

```
python erdos30-lower/verify_singer73.py
```

The verifier uses only Python's standard library and exact integer and rational arithmetic. It checks every assertion described above, writes JSON to stdout, and exits nonzero on any failed assertion. The captured output is `singer73-verification-output.json`; the command, interpreter version, hashes, stderr, and exit status are in `singer73-verification-receipt.txt`.

No Lean compilation is claimed for this artifact. A compact Lean certificate can encode D and B as explicit finsets, prove cardinality and finite difference/sum uniqueness by kernel computation, and encode the 648 affine-crop inequalities as a finite enumeration. The generic statement that circular six-window checks imply the arbitrary affine-crop bound should be proved separately from those arithmetic checks.
