# Positional sign identities in the first partition row

Normalize the nine signs at zero to +1 and reflect x to −x to make the first positive-degree sign +1. In radix b, let d be the contribution of the lowest nonzero digit of n. A digit character satisfies a(n)=a(d)a(n−d) at every n with at least two nonzero digits. Independent signs are allowed at every single-digit index. This includes arbitrary digit tables at every position, without periodicity or a fixed digit table.

For every radix from 2 through 16, flatness through unshifted degree 43 forces a violation in the first row. The other eight signed rows are unrestricted. For radices 17, 18, 19 and 20 the corresponding upper cutoffs from this test are 53, 59, 43 and 47.

Let A and C denote the first row and the entire product. The support of C modulo 2 is the ordinary partition parity with part sizes 1 through 9. The ghost coefficients of C/A vanish at indices coprime to 210 because every higher-row summand in its logarithmic derivative is supported on multiples of its weight. The primary enumeration checks these necessary equations modulo 65521. The independent enumeration computes C/A by series division first, then tests its logarithmic derivative modulo 1000003. Each program allows all remaining digit signs and both target signs on the odd support. Emptiness therefore rules out a genuine nine-row product in this class.

The stored positive pairs concern the projected equations. The full unrestricted factorization remains open.

## Multiple violations

Every full product flat through unshifted degree 67 has at least three distinct first-row violations in each radix 2 through 12. Degree 71 forces at least four in each of these eleven radices. One index may violate the rule in different bases. The entries below are the last surviving degrees of the necessary equations. The two modular algorithms generate identical populations at each degree. Their terminal positive witnesses satisfy the original projected equations in unbounded integer arithmetic.

| Radix | No violations | At most one | At most two | At most three |
|---:|---:|---:|---:|---:|
| 2 | 42 | 52 | 58 | 60 |
| 3 | 42 | 58 | 58 | 60 |
| 4 | 42 | 52 | 66 | 66 |
| 5 | 42 | 52 | 60 | 60 |
| 6 | 42 | 58 | 60 | 60 |
| 7 | 42 | 52 | 58 | 60 |
| 8 | 42 | 52 | 60 | 70 |
| 9 | 42 | 58 | 66 | 66 |
| 10 | 42 | 58 | 60 | 66 |
| 11 | 42 | 52 | 58 | 58 |
| 12 | 42 | 58 | 66 | 66 |

Run `node verify.cjs` for the complete replay, including both independent searches, integer witnesses and all per-degree counts. Each algorithm takes 51,310,823 visits across the 52 cases.
