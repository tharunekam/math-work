# Complete input intervals for the two-coefficient search

For a positive triple a<b<c, call x a mark if x is a positive integer and (1+ax)(1+bx)(1+cx) is a square. This calculation selects every c≤10^12 with at least two marks at x≤8192 for (a,b)=(1,2), then determines every mark through x=10^120 on every selected curve.

| Marks in that interval | Curves |
|---:|---:|
| 2 | 653 |
| 3 | 883 |
| 4 | 10 |
| 5 | 1 |

There were 11,025,395 incidences in the initial interval and 1,547 eligible curves. The five-mark curve is (1,2,53), with marks 1,8,12,25,840. For c=712531 the marks are 4,12,356264,319786259687. For c=27210751 they are 24,1064,13605374,3105744484. The JSON ledger retains all rows, including curves with only two marks. The upper limit on x is part of this computation.

## Selecting coefficients

At fixed x write (1+ax)(1+bx)=d u² with d squarefree. Then 1+cx=d s² is necessary and sufficient. Both d and u are coprime to x, and d u²≡1 modulo x, so all residues for s are u times the square roots of 1 modulo x. Chinese remaindering combines the two signs at odd prime powers and every root at a power of two. For modulus 1 there is one residue. Taking the nonnegative representatives and incrementing s by x generates every eligible coefficient. The code partitions the allowed coefficients into disjoint intervals. It estimates the initial progression index with a square root and checks the adjacent exact progression values against the lower endpoint. It checks each recorded product by integer square root.

## Projecting every input in a bounded interval

For fixed c the kernel d of 1+cx is supported on the prime divisors of (c−a)(c−b). Indeed a prime dividing d divides the product of the other two factors at a mark, and cannot divide x. Subtracting the corresponding two original linear factors proves the claim. Test all squarefree products of the support. Both (1+ax)(1+bx) and 1+cx must belong to the same square class d. The modular filters exhaust possible x at the indicated small moduli. For an odd prime p dividing c, membership of 1+cx in that class also requires d to be a nonzero square modulo p.

Set h=b−a, H=2abx+a+b, and D equal to the squarefree part of abd. Completing the square gives H²−DV²=h² for an integer V. If D=1, the positive factors H−V and H+V divide h² and give a finite enumeration. Otherwise choose V>0. Write g=gcd(H,V), H'=H/g, V'=V/g, m=(h/g)². Then g divides h and V' is coprime to m. For r≡H'/V' modulo m we have r²≡D modulo m. The fraction A/V', where A=(H'−rV')/m, is reduced, since a common prime of A,V' would also divide H'. Its distance from (√D−r)/m is exactly 1/[V'(H'+√D V')], strictly smaller than 1/(2V'²). Legendre's criterion puts this fraction among the regular continued-fraction convergents, also for negative starting values. The signed quotient uses mathematical floor, with the irrational remainder taken on the correct side for a negative denominator. Denominators are nondecreasing, so once D(gV')²≥Hmax² the remaining possibilities are out of range. For each recovered H, divisibility, the source kernel square, and the full original product square are checked by exact integer arithmetic.

For (1,2), h=1 and the norm is one. An independent program takes every positive power of the smallest positive integral norm-one unit in each nonsquare D, stopping at H=4·10^120+3. The smallest integral norm-one unit is found among the convergents of √D. The split case has no positive x. This second implementation reproduces the detailed ledger, in addition to the separate continued-fraction algorithm's matching mark counts. Small direct product checks compare the generalized algorithm on 378 curves through x=1200 with 110 positive curve/input incidences.

## Reproduction

```sh
node arbitrary-projection.mjs controls
node arbitrary-projection.mjs 1 2 8192 1000000000000 120
node one-two-crosscheck.mjs
```

The first two commands verify the direct controls and reconstruct the exact seed selection and general projector. The last command verifies every detailed unit-orbit row against the JSON file.
