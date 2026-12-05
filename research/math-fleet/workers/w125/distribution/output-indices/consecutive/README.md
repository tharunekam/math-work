# The longest run of triangular output indices has length 57

Let $T(j)=j(j+1)/2$ and let $D$ concatenate adjacent absolute differences of decimal digits. Set $B=\{j\in\mathbb N:\exists m\in\mathbb N,\ D(m)=T(j)\}$. The longest run of consecutive integers in $B$ has **exactly 57** members. Every index from 787 through 843 belongs to $B$, and no 58 consecutive nonnegative indices belong to $B$.

In particular any list of 58 successive triangular numbers contains one which is impossible as the difference output of *any* decimal integer. This applies to the output side of A087597. The explicit preimages for the lower bound here are arbitrary integers.

## The attainable run

The [certificate](run-certificate.json) gives a positive decimal preimage for each of the 57 values. For example $D(3011180)=310078=T(787)$ and $D(3050739)=355746=T(843)$. Both replays recompute the adjacent differences and triangular numbers. A walk on the digits $0,\ldots,9$ realizes a difference word precisely when each requested edge length can be taken from the current digit. We start the explicit positive preimages at a digit from 1 to 9.

## A suffix obstruction at every precision

For an upper bound, allow all ten starting digits. From a set of possible endpoints $S$, a requested difference $d$ gives the next set $((S+d)\cup(S-d))\cap\{0,\ldots,9\}$. The word is impossible when the set becomes empty. A suffix of a realizable word is always realizable, since it describes the end of the same walk. Initial zero differences can be added without changing the set of endpoints.

Put $q=10^t$. The suffix of length $t$ of $T(j)$ depends only on $j\bmod 2q$. Let $R_t$ consist of the residues $0\le j<2q$ for which every one of the 58 padded suffixes
$$T(j+s)\bmod q,\qquad 0\le s<58,$$
can be read by the walk. At $t=5$, both verifiers exhaust all 200,000 starting residues, including runs crossing the period boundary. Exactly 88 survive. To produce $R_{t+1}$, test the ten lifts $j+2hq$ ($0\le h<10$) for each survivor. Every true run must survive every one of these tests.

Exact iteration through $t=43$ gives 96 survivors at $t=42$ and 94 at $t=43$. At these two levels the certificate expresses every residue in the form $A10^t+B$ with positive rational $A$ and bounded rational $B$. The certificate lists the two finite tables, indexed by parity. The bounds $\min A=1/25$ and $|B|\le43$ follow directly from their entries. Rational reconstruction only suggested the tables; exhaustive residue comparisons establish both base cases.

## A finite induction that covers unboundedly many digits

Suppose a residue at precision $t$ has the listed expression $Aq+B$ of the right parity. Every possible child then has the expression $Cq+B$ with $C=A+2h$. Accepted table transitions have $(C/10,B)$ in the opposite-parity table. This identity of coefficients makes them valid *as candidate labels* at every larger precision of the same parity. The induction needs only containment in these tables.

Across the two parities there are 1,900 transitions. Exactly 190 have the listed successor. For each of the remaining 1,710, the certificate verification finds one $s$ for which the putative triangle's suffix remains impossible for **every** precision of that parity starting at $t=42$ or $43$. Here is the all-precision calculation.

Let $t_0$ be the corresponding base precision, $Q_0=10^{t_0}$ and $Q=100^l Q_0$. Pad the residue of $T(CQ_0+B+s)$ modulo $10Q_0$ to $t_0+1$ digits. In every rejected transition the chosen suffix consists of ten initial digits, a constant middle digit $d$ repeated $m$ times, and ten final digits. Write $W(Q)$ for the integer of the same padded word after inserting $2l$ additional copies of $d$ into the middle. Its value is affine in $Q$, by the geometric-series formula for a repeated digit. Its digit length convention ensures $0\le W(Q)<10Q$.

The independent JavaScript replay evaluates
$$Z(Q)=\frac{T(CQ+B+s)-W(Q)}{10Q}$$
at $Q_0,100Q_0,10000Q_0$. Each value is an integer and $Z(10000Q_0)-Z(100Q_0)=100(Z(100Q_0)-Z(Q_0))$. Since the numerator is quadratic in $Q$, $Z(Q)$ has the form $aQ+b+c/Q$. The last identity forces $c=0$. All later successive increments are therefore 100 times the preceding one, so every $Z(100^l Q_0)$ is an integer. This proves the proposed decimal word gives the correct suffix indefinitely. The Python replay obtains the same identity separately by reducing the quadratic coefficients modulo a fixed common denominator and verifying the resulting affine word formula.

The walk after the first ten digits and the original middle run is at a set $S$ unchanged by two more steps of length $d$. Reading the last ten digits from $S$ gives the empty set. Both assertions are checked for each rejected transition. Induction over pairs of additional middle digits therefore proves impossibility for every $l\ge0$.

It follows that the residue of any true run at every $t\ge42$ must lie in the appropriate table. Every such residue is at least $10^t/25-43$, which tends to infinity. A fixed nonnegative start $j$ equals its own residue for all sufficiently large $t$, a contradiction. Combined with the 57 explicit witnesses this proves the exact maximum.

## Reproduction

Run from this directory.

~~~sh
python3 runs.py > reproduced.json
cmp reproduced.json run-certificate.json
node verify.mjs
~~~

The JavaScript check enumerates the digit transitions directly from ordered pairs of digits, exhausts the initial residues and all finite lifts, and uses the three-value quadratic argument for the infinite step. Its result is 96 even templates, 94 odd templates, 1,710 excluded transitions, 190 retained transitions and 57 consecutive witnesses. This is a written theorem with two exact integer verifiers. The [predecessor's walk and counting results](https://github.com/tharunekam/math-work/blob/6409cbd5198da6b55915efc5a964dddcf1741651/research/math-fleet/workers/w109/runs/a087597/digit-language/OUTPUT_INDICES.md) establish the earlier density estimate.
