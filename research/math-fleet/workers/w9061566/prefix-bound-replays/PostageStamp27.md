# A 105-pair certificate for the 27-point exclusion

Every finite set of nonnegative integers whose two-fold sumset contains all of [0,328] has at least 28 elements. The following count uses the published exact two-stamp postage-stamp ranges for 1 through 24 nonzero denominations.

Suppose a cover has at most 27 members. Delete members exceeding 328 and add unused integers in [0,328] until the cover has exactly 27 members. Write them in increasing order as $0=a_0<a_1<\dots<a_{26}$. Coverage of zero forces $a_0=0$.

Let $R(j)$ be the maximum consecutive range from zero obtainable with at most two stamps of $j$ distinct positive integer denominations. Put $R(0)=0$. The exact values of $R(0),\ldots,R(24)$ are

```text
0, 2, 4, 8, 12, 16, 20, 26, 32, 40, 46, 54, 64,
72, 80, 92, 104, 116, 128, 140, 152, 164, 180, 196, 212.
```

Kohonen and Corander give the unrestricted values and extremal bases in Table 4. Section 5 identifies the earlier calculations and reports their exhaustive calculation for 24 denominations. The added zero converts “at most two stamps” into the present convention of two summands with repetition. [Kohonen and Corander, *Addition Chains Meet Postage Stamps*, Journal of Integer Sequences 17 (2014), Article 14.3.4](https://cs.uwaterloo.ca/journals/JIS/VOL17/Kohonen/kohonen2.pdf).

For $1\le j\le25$, the targets $0,\ldots,a_j-1$ can only use members of $\{a_0,\ldots,a_{j-1}\}$. Thus $a_j\le R(j-1)+1$. Give the final element the trivial upper bound 328. The resulting componentwise upper bounds $U_j$ are

```text
0, 1, 3, 5, 9, 13, 17, 21, 27, 33, 41, 47, 55, 65, 73,
81, 93, 105, 117, 129, 141, 153, 165, 181, 197, 213, 328.
```

If a target $s\ge223$ is represented by $a_i+a_j$ with $i\le j$, then $U_i+U_j\ge223$. For $j=0,\ldots,17$ there are no such indices. For the remaining rows the counts are

| Larger index $j$ | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum admissible $i$ | 18 | 17 | 16 | 14 | 13 | 11 | 8 | 5 | 0 |
| Number of indices | 1 | 3 | 5 | 8 | 10 | 13 | 17 | 21 | 27 |

These rows contain 105 unordered pairs. A fixed pair represents exactly one target, and the interval from 223 through 328 has 106 targets. This is a contradiction.

The calculation uses the published finite range bounds as inputs. The independent search in `residue_check.cpp` derives the same exclusion directly from representation counting and separate finite enumeration. The displayed pair count can be replayed with standard Python.

```python
R = [0, 2, 4, 8, 12, 16, 20, 26, 32, 40, 46, 54, 64,
     72, 80, 92, 104, 116, 128, 140, 152, 164, 180, 196, 212]
U = [0] + [r + 1 for r in R] + [328]
rows = [sum(U[i] + U[j] >= 223 for i in range(j + 1)) for j in range(27)]
assert rows == [0] * 18 + [1, 3, 5, 8, 10, 13, 17, 21, 27]
assert sum(rows) == 105 < 328 - 223 + 1
```
