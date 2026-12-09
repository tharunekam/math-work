# Independent review of the cubic search at fixed leading output coefficient

In the separated cubic plateau class the centered input numerator is $R=r_0+r_1X+r_3X^3$ with $r_0>0$ odd and $r_1r_3\ne0$. The output triangular index is $S=s_0+s_1X+s_2X^2$. For each fixed $s_2>0$, the construction bounds all other coefficients intrinsically, including the terminal value $s_0$. The recorded run covers every $s_0\ge2001$ when $1\le s_2\le600$. Together with the earlier independently reviewed terminal search, this excludes that leading range for every normalized terminal $s_0\ge0$. There is no global bound on $s_2$ in either result.

| Source | SHA-256 |
|---|---|
| [Fixed-leading cubic construction](../pell/cubic-leading-construction.md) | dc65dcd01c10000ba50a1b4576c1887fc349f0ababd81a3998e9c62237c3d4ea |
| [Program](../pell/cubic_leading_only.py) | 32a0b9411669c381c8162acc51e12a69b8cbb87f6d14a918e7bade7f539a0d7f |
| [Result](../pell/cubic-leading-only.json) | 738f65e60f592bd77986a97830518262f8f0861b774a3a93fd1df52e015a08a6 |
| [Leading-group inversion](../pell/inverse_cubic.py) | a919930e679fafe4ac7080a92043946160f2839c74d72e268c5dc65acbd5a8e8 |
| [Digit-path routines](../pell/inverse_cubic_shifts.py) | f5fbc7888acd283919c585f4bc7e3a9ae449a1776cdb81f843818c179fc9df11 |

Write $B_i=[X^i]5(S^2+S)$ and $E_i$ for its signed digit group. The branch $S\mapsto -S-1$ permits $s_0\ge0$. Since $r_0r_1$ and $r_0r_3$ are nonzero, $B_1=5(2s_0+1)s_1$ and $B_3=10s_1s_2$ are positive. This forces $s_1,s_2>0$ for this support, without assuming coefficientwise positivity of general triangular-index polynomials. The input root is normalized independently, with either sign allowed for $r_1,r_3$.

The fixed group $B_4=5s_2^2$ has finitely many digit paths. Each fixes its starting and ending digit and the signed value $E_4\ne0$. Its allowed ending digit and the leading square condition give the three possible leading coefficient forms from the prior inverse argument. Since $r_1^2/8$ and $r_0r_3/4$ are integers and $r_0$ is odd, both $r_1$ and $r_3$ are divisible by four. The equation $r_1r_3=-4E_4$ consequently gives $|r_3|\le |E_4|$ and $r_3\mid E_4$. The high-group loop tests both signs of every allowed $r_3$ within precisely that bound and determines $r_1$.

Given $r_1$, the signed value $E_2=-r_1^2/8$ and the entering digit determine all of $B_2$ and its ending digit. There are exactly ten entering digits to test. The equation $B_2=5(s_1^2+(2s_0+1)s_2)$ then gives $s_1^2+2s_0s_2=W$ for the fixed integer $W=B_2/5-s_2$. If $W$ is not integral or $W\le2s_{\min}s_2$, no positive $s_1$ with $s_0\ge s_{\min}$ is lost by discarding the branch. Otherwise one tests all residue classes solving $s_1^2\equiv W\bmod 2s_2$ with $1\le s_1\le\lfloor\sqrt{W-2s_{\min}s_2}\rfloor$. The program handles the zero residue by starting at the modulus and includes the endpoint. Every $s_0$ is then forced, with no independently imposed upper bound.

Finally, the group $B_3$ fixes the possible signed values $E_3$ compatible with both of its boundary digits; enumerating all paths recovers every candidate $r_0=-4E_3/r_3$. The positive odd root, the bottom units digit, and groups $0,1$ are checked against their exact signed equations. In particular $9-8a_0-r_0^2$ is divisible by eight for odd $r_0$, so its integer division in the code loses no case. Middle unsigned-path filters are only necessary prefilters; the surviving paths undergo the full signed checks.

I ran the frozen program on the complete published parameters. Its parsed JSON exactly matched the stored receipt, with a zero exit code and empty standard error. It counted 3,739,928 square-congruence solutions, with largest derived terminal 429,757,677; 84,940 passed the middle unsigned tests, and no complete identity remained. These counts include parameter-path multiplicities. This is ordinary mathematics and integer computation, with no Lean run or full A087597 result. [Previous terminal-range review](primitive-cubic-review.md)
