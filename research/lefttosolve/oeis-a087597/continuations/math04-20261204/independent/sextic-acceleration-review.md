# Equivalence of the two signed sextic searches

The accelerated generator enumerates exactly the same intermediate coefficient tuples as the baseline for every positive leading value \(b=b_4\) and every allowed \(W=B_4/5\). The digit and terminal checks that follow those tuples agree. The faster implementation can therefore be used for a complete fixed-leading interval under the previously reviewed signed sextic hypotheses. A claim about an individual interval still requires a completed execution and its receipt. [Signed sextic review](sextic-and-degree-partition-review.md)

## Exact finite interval

The variable \(c=-b_2\) is positive, as are \(b_1,b_3,b\). Let \(y=2b_0+1\) be a positive odd integer. In the baseline, the middle constraints are

\[
 b_1=cb_3/b,\qquad W=yb+2cb_3^2/b+c^2,\qquad
 b_1^2\ge yc,\quad yb_3\ge 2b_1c,\quad b_3^2\ge2cb.
\]

The inequalities from groups two and three are equivalent to \(2c^2/b\le y\le cb_3^2/b^2\). Substitution into \(W\), along with \(y\ge1\), gives the exact real interval

\[
 \max\!\left(2cb,\frac{b(W-c^2)}{3c}\right)
 \ \le b_3^2\le\
 \min\!\left(\frac{b(W-3c^2)}{2c},\frac{b(W-c^2-b)}{2c}\right).
\]

Combining \(W\ge3c^2+2cb_3^2/b\) with \(b_3^2\ge2cb\) gives \(W\ge7c^2\). The generator therefore loses no positive \(c\) by ending at \(\lfloor\sqrt{\lfloor W/7\rfloor}\rfloor\). Conversely, given this interval and the equations for \(b_1,y\), all three coefficient inequalities and \(y\ge1\) follow. Values \(W\le0\) have no possible tuples.

## Integral residues and endpoints

Set \(g=\gcd(c,b)\), \(b_3=(b/g)z\), \(b_1=(c/g)z\). This represents each positive integer pair obeying \(b_1=cb_3/b\) exactly once. With \(D=2(c/g)(b/g)\), positive odd integral \(y\) requires
\[
 Dz^2\equiv W-c^2-b\pmod{2b}.
\]
The interval already enforces positivity. Because \(2b/g\) divides both \(D\) and \(2b\), it must divide the right side. The preliminary test depends only on \(c\bmod2b\), since that residue fixes \(g\) and \(c^2\bmod2b\). A zero residue begins at \(2b\), correctly omitting \(c=0\).

For each actual \(c\), divisibility by \(\gcd(D,2b)\) is necessary and sufficient to reduce the congruence to \(z^2\equiv t\bmod m\) with \(m=2b/\gcd(D,2b)\). The table tries every residue \(0,\ldots,m-1\) and includes every root, also the single class when \(m=1\). Writing \(L,H\) for the integer lower and upper bounds on \(b_3^2\) after ceiling and floor, the program's endpoints are
\[
 z_{\min}=1+\left\lfloor\frac{\lfloor\sqrt{L-1}\rfloor}{b/g}\right\rfloor,\qquad
 z_{\max}=\left\lfloor\frac{\lfloor\sqrt H\rfloor}{b/g}\right\rfloor .
\]
Here \(L\ge 2cb\ge2\), and empty intervals are discarded before taking the square roots. Iterating every valid class through these inclusive endpoints neither duplicates nor omits an admissible \(z\). Reconstructing \(y,b_0\) therefore yields exactly every baseline tuple \((c,b_3,b_1,b_0)\) with the required nonnegative coefficients.

## Implementation and replay

I checked the high-group inversion, the ten initial digits of group four, the divisibility of \(B_4\) by five, and the four formulas for \(B_1,B_2,B_3,B_6\) against the baseline. The entire loop beginning with the signed inversion of group seven, including all terminal checks and construction of a prospective hit, has identical Python abstract syntax in the two versions.

The stored deterministic comparison ran on 1,788 small pairs and 700 additional seeded pairs. I reran it locally and matched the full receipt with exit zero and empty stderr. For all 2,488 pairs the literal baseline parameter set equals the accelerated set, and the accelerated list length equals that set's cardinality. The total was 11,246 tuples. I also used the accelerated complete checker on \(b=1,\ldots,12\) and separately \(b=40\); both matched every baseline count, maximum and empty hit list. The mathematical equivalence above covers inputs outside these finite tests. This review used ordinary arithmetic and software, with no Lean or official checker run.

| Reviewed item | SHA-256 |
|---|---|
| [Acceleration derivation](../pell/sextic-parameter-acceleration.md) | 6ad014ece9176b75ee2290e7d48222e37b2f72d077342aa05865687e0331f3e4 |
| [Accelerated tuple generator](../pell/sextic_parameters_fast.py) | 34f82551b9a67d74ceae6112ff1cc38e7b147e4a5ebb6bb6956ed7a3221ee83f |
| [Accelerated checker](../pell/sextic_fast.py) | 62678148e68a3896a96441c9d9f7adac00fbeed3893c9f8dbd04d188e410dbaf |
| [Baseline checker](../pell/sextic_signed.py) | a69e32f0dde280834ef4590239aa1972b15ccd405f6506d05aa64b75c47f6155 |
| [Parameter comparison](../pell/sextic_parameter_check.py) | f608898ef8b353edbca2d7651b7cef9eb23f7b07969cf8635c7df0b08f5fb244 |
| [Parameter comparison receipt](../pell/sextic-parameter-check.json) | 77dce055375e855584eaef31f5444b389ed5612a93c8b2859ee973e4d5fdbdb2 |
