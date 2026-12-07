# A087597 inverse-output enumeration

For a specified integer output-index polynomial $S$, the inverse search checks **all integral input coefficient choices within the separated plateau case**. The input index is $P(10^k)/3$ with $P\in\mathbb Z[X]$, positive leading coefficient and $3\mid P(1)$. Write $B=5(S^2+S)$, $d=\deg B$, and $t=\deg P$. The reviewed calculation assumes $d<2t$, coefficientwise nonnegative $B$, and an eventual output equal to $B(10^k)/10$. An unrestricted claim about terminating leading digits or other input parameterizations would be larger than this result. This is ordinary mathematics and an integer computation, with no Lean run.

The coefficient lists supplied to the program are in ascending degree and terminate in the nonzero leading coefficient. Trailing zero entries would change its array-length degree; the supplied bounded drivers use the requisite representation. The digit inverse may use substantial resources on large instances. Completeness here concerns the candidate enumeration when the calculation finishes.

## Degree and coefficient coverage

Set $R=\pm(2P+3)$, choosing the sign to make $R_0>0$. The constant is an odd nonzero integer, and the nonconstant coefficients are even integers. Let $u<t$ be the second-highest supported exponent, possibly zero. The term of degree $t+u$ is the highest nonzero term of $R^2$ below $2t$, with coefficient $2R_tR_u$.

Let $B_i$ denote the coefficient of $X^i$ in $B$. For large $k$ the decimal digits of nonzero $B_i$ occupy separated groups in the difference word, starting at position $ik-1$. For $i=0$, the formal place $-1$ is zero because $B_0=5S_0(S_0+1)$ is divisible by ten. Between groups, zero differences preserve the current input digit. Put $E_i$ equal to the signed value of the difference group, with sign upper input digit minus lower input digit. A nonempty group has $E_i\ne0$ by its lowest nonzero digit modulo ten. In particular the highest nonempty group really gives a nonzero internal coefficient.

Write $a_0$ for the units digit of the input, $h$ for its leading digit and $2tk+c$ for its length along an infinite subsequence. Fixing the finitely many possible digit signs on a subsequence, the standard subtraction of the input from ten times itself gives
$$
R^2=8h10^cX^{2t}+9-8a_0-8\sum_{i=0}^d E_iX^i .
$$
Therefore $d=t+u$ and $d/2<t\le d$. This explains both ends of the degree loop, even when the next coefficient is the constant. At the top $R_t^2=8h10^c$. With $1\le h\le9$, integral even $R_t\ne0$ and integral $c$, the only possibilities for $(h,|R_t|)$ are $(2,4\cdot10^j),(5,2\cdot10^j),(8,8\cdot10^j)$ with $j\ge0$. They follow by checking the 2- and 5-adic valuations and the square classes of the remaining one-digit factors. The case $h=5,j=0$ includes $c=-1$. The coefficient at $d$ gives $R_t R_u=-4E_d$, so $|R_t|\le4|E_d|$. The upper bound depends on the fixed output data; it introduces no externally chosen input coefficient limit.

## Digit paths and both signs of the input root

For old input digit $a$ and difference digit $\delta>0$, the next digit must be one of $a-\delta,a+\delta$ in $[0,9]$. A zero difference forces equality. The program retains the next digit and the signed weighted sum, then carries the final digit forward across the unoccupied positions. Inverting $B_0$ in this fashion implements $R_0^2=9-8a_0-8E_0$; choosing its positive square root preserves the branch where the unnormalized constant $2P_0+3$ was negative.

For degree $i\le t$, the convolution for $[X^i]R^2$ determines $R_i$ after subtracting known terms and dividing by $2R_0$. Exact divisibility and evenness are necessary. Coefficients strictly between $u$ and $t$ vanish by definition. For $t<i\le d$ the entire convolution is known and compared with $-8E_i$. Coefficients at $d<i<2t$ must vanish. The last checks match the final digit $h$ against the exact power-of-ten ratio and choose the root orientation which gives positive leading coefficient for $P$. This verifies that filtering by a top pair never loses a possible choice because of an unknown sign.

Conversely, an accepted path corresponds at every sufficiently large $k$ to a real decimal input word: retain the chosen digits between groups, and extend the final digit $h\ne0$ up to the prescribed length $2tk+c$. The gaps are positive at large $k$ because $2t>d$. The telescoping equality gives that word the integer value $P(10^k)(P(10^k)+3)/18$, and reading its differences gives $B(10^k)/10$. The final divisibility check ensures $P(1)\equiv0\pmod3$. For a fixed $S$, negative entries inside its coefficient list are allowed. The essential output requirement is that $5(S^2+S)$ have nonnegative coefficients. The triangular values for $S$ and $-S-1$ coincide.

## Independent tests

I enumerated every input digit string of length two, three and four and directly constructed the sets of possible final digits and signed differences. Comparing with the program for all ten possible start digits and every difference word of widths one through three gave agreement on **11,100** start-digit/word pairs, including leading and internal zeroes.

For an independent numerical round trip, I used leading numerators $a=2,4,10,20,40$ and positive-degree coefficient patterns $(a)$, $(-10,a)$, $(10,0,a)$, $(6,-4,a)$ and $(0,-6,2,a)$, listed in ascending powers starting at $X$. I combined them with constants $-9,-4,-1,0,1,2,4,5,9$, retaining the integral-index and separated-plateau examples. I computed literal decimal differences by integer division and positional weights, recovered $B$ from base-$10^{12}$ chunks, and independently matched the forward value at exponent 17. All 79 examples were returned by the inverse; each returned exactly one polynomial, and each gave the same forward value at the independent exponent 23. These examples test inversion of the general nonnegative difference data. They do not assert triangularity of those 79 outputs.

As a signed-index test, $S$ with coefficient list $(1,2,-1,2,1)$ gives $S^2+S=(2,6,1,2,12,0,2,4,1)$ in the same notation. It passes the nonnegativity filter; the inverse returned no candidate for this fixed $S$. Thus nonnegative output coefficients cannot justify a positive-only search on $S$ itself. The recorded positive and signed driver boxes limit the output polynomials examined; they place no additional bound on input coefficients for a fixed $S$ inside their scope.

Counting support patterns independently gives 126,294 positive-box polynomials and 389,280 signed-box polynomials, in agreement with the stored records. These are sizes of the primitive exponent-support boxes after their gcd filter. The signed file records 11,557 with nonnegative prescribed differences. I did not rerun both complete output boxes for this review.

## Reconciliation with the author's written construction

The fixed-output completeness statement in the frozen construction note has the same separated-plateau scope. Its alternative proof of integral output indices is valid there. With the groups of $100Q$ rather than $10Q$, the signed multiplier in the input square is $-4/5$. Since every such coefficient is integral and the top input term has strictly higher degree, all signed groups are divisible by five. Their unsigned groups have the same units digit up to sign. For $G=5(R-1)/2\in\mathbb Z[X]$, the equation $100Q=2G^2+10G$ then forces $G\equiv0\bmod5$. This proof does not presume that the coefficients of the chosen output index are all nonnegative.

The note’s upper-gap degree bound $t\le5u$ also has a valid coefficient count. Here $u>0$, $t\equiv u\bmod2$ and $s=(t+u)/2$. If $t>5u$, parity implies $t\ge5u+2$, giving $t-1-s\ge2u$ successive zero Taylor coefficients. The low-degree truncation has degree at most $2u$ and nonzero constant. Its square-root recurrence therefore propagates those zeros to all higher orders, contradicting the nonzero coefficient at $s>u$. This provides another intrinsic degree restriction. The specialized higher-degree and cubic endpoint programs are separate implementations; the exhaustive digit checks and 79 end-to-end tests above concern the generic fixed-output program alone.

| Checked source or bounded record | SHA-256 |
|---|---|
| [Inverse enumeration](../pell/inverse_output.py) | a8bc3dec4afacbd81aab963d7f8b60f4049f27733a92b2962381982dfd14ff69 |
| [Written construction and scope](../pell/inverse-output-construction.md) | 95680830159de041f3edcc0184154554d310a600be6d7757df26b77f439e142c |
| [Author’s decimal round trips](../pell/inverse_output_selfcheck.py) | 1f6fcd86c591be587389e61386dc95f05d875064f9e1dda52440ca024bca9985 |
| [Positive output coefficient box](../pell/inverse-output-bounded-recheck.json) | afb8b43eaea8e9b2e9655dcb4618c30fa96d6fba717315e3bf0bf8e15a30e468 |
| [Signed output coefficient box](../pell/inverse-output-signed.json) | 0dc9e8c556128a3d6374f8bd7ca0be841e999dc974433f22b51d50cb2fca44bb |
