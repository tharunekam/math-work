# A test for numerical equality with arbitrarily many moving bands

Consider the actual finite ordinary and exceptional sums in the adjacent-support problem of @kamijyojapan. For a positive integer $H$, write each positive physical exponent as
\[
                x=vH+e,\qquad v\ge0,\quad e\in\mathbb Z.
\]
The two sets may contain arbitrarily many different velocities. Marks at the same velocity on one side have distinct offsets; equal offsets at different velocities are permitted. If $v=0$, the fixed offset is the actual positive exponent.

Put $D=\max\{\sum_{S}\max(0,-e),\sum_{T}\max(0,-e)\}$. Evaluate a moment on the offset weights $2^e$ with all occurrences retained, including equal weights from distinct velocities. Let
\[
 B=2^D\max\{W_1((2^e)_S),\,W_3((2^e)_T)\}.
\]
This is an integer. Suppose $2^H>B$ and at least one mark has positive velocity. Numerical equality then entails the following conditions.

1. Both sides have a moving mark. Their least moving velocities agree, say at $u$.
2. Let $k,j$ be their total moving counts, and let $a,b$ be their respective counts **in the first occupied positive band $u$ alone**. If $j+2>k$, $2a\ge k+1$. If $j\ge k+1$, also $4a\ge3(k+1)$ and $3\mid a$. If $k>j+2$, $2b\ge j+3$. The case $k=j+2$ is impossible.
3. The full tied-class, odd-part and endpoint-power conditions in [MinimumVelocityMajority.md](MinimumVelocityMajority.md) apply to the actual offsets of that first band.

In particular, **if the first positive band contains at most seven ordinary and at most seven exceptional exponents, the numerical values differ**, even when later bands contain arbitrarily many exponents. This follows from the previously established $k\ge15,j\ge13$ for nonconstant identities. No global limit on the number of occupied bands, on their separation in the integer velocity coordinate, or on the total number of marks is imposed. The size condition $2^H>B$ must still hold.

### Proof

Replace each weight by $2^e X^v$, form its usual moment polynomial, and multiply both polynomials by $2^D$. All terms are nonnegative integers because $D+\sum_{I} e\ge0$ for every subset. The sum of each polynomial's coefficients is at most $B$, by evaluation at $X=1$. Consequently each coefficient is an actual base-$2^H$ digit. Numerical equality evaluates the two scaled polynomials at $X=2^H$. The uniqueness of base-$2^H$ digits gives a polynomial identity in $X$. Positivity forces the stated common first positive velocity, and [the majority theorem](MinimumVelocityMajority.md) supplies the other conditions. A nonzero polynomial identity with the actual offsets gives a positive collision ray by integer translations sufficiently far to keep every mark positive and distinct.

### Bounds using only cardinality and offset width

If every offset lies in $[-E,E]$ and both cardinalities are at most $N$, then $D\le EN$ and
\[
       B\le 2^{EN}\,(3)_N(1+2^E)^N
         \le (3)_N\,2^{(2E+1)N}.
\]
For offsets in $[0,E]$, omit $2^{EN}$. These are sufficient bounds. With offsets in $[0,6]$, or in $[-3,3]$, the first-band multiplicity limit of seven is automatic. More generally, the remainder test permits large offset spans or many marks elsewhere when the exact integer $B$ fits the base.

For the wide registered residual this includes a positive fixed base followed by arbitrarily many occupied bands and any number of adjacent pairs within them. For the narrow residual the same test is valid when its hypotheses are realized; the earlier empty-base theorem already covers the carry-free case in which all marks move. The existing [four-band theorem](FiniteExponentBands.md) instead requires the coefficient bound only through a specified early degree and allows unrestricted marks past that degree. Neither argument disposes of the entire registered residual.

[The audit](verify-minimum-band-test.cjs) constructs each graded coefficient by literal subset enumeration. Independently, it evaluates each numerical moment by elementary symmetric recurrence and reads its digits by integer division. [The receipt](minimum-band-test.json) records 240 finite pairs, 236 with negative offsets, and 20,507 exact digit comparisons. The test instances include up to eleven positive bands.
