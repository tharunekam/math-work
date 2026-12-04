# Fixed rational formulas on the Sadowski Pell family

I verified the argument that if a fixed $x\in\mathbb Q(t,s)$ takes **positive integer values** with $(1+x)(1+vx)(1+cx)$ square at infinitely many positive integral pairs on $s^2=33t^2+46t+17$, it is one of the five known inputs. Here $v=12t+7$ and $c=12t^2+19t+8$. A sixth input at an individual parameter, or a succession of sixth inputs with no common fixed formula, remains possible.

## Denominators and integral points

In $K=\mathbb Q(\sqrt{33})$, $\eta=33t+23+s\sqrt{33}$ has norm $-32$. Its inverse therefore also belongs to $K[t,s]$, and the trace and difference recover $t,s$ from $\eta$ and $\eta^{-1}$. Write $x=N(\eta)/D(\eta)$ with coprime polynomials over $K$, take algebraic-integer coefficients after scaling, and clear denominators in a Bézout relation to obtain $UN+VD=C\ne0$ in $\mathcal O_K[\eta]$. At integral $x,t,s$ with $D(\eta)\ne0$, the value $D(\eta)$ divides $C$. Writing $D=\eta^aD_0$ with $D_0(0)\ne0$, we have $D_0(\eta)\mid C$ as well. When $t,s>0$ run over an infinite set, some subsequence has $\eta\to+\infty$ and $\eta^\sigma=-32/\eta\to0$. A nonconstant $D_0$ makes the absolute norm of $D_0(\eta)$ unbounded because its second factor tends to $D_0^\sigma(0)\ne0$. This contradicts divisibility. Hence $x$ belongs to $K[t,s]$. Averaging its polynomial expression with its coefficient conjugate descends it to $\mathbb Q[t,s]$.

Let $X$ be the smooth projective conic and consider the normalization of the double cover given by $y^2=(1+x)(1+vx)(1+cx)$. For a geometrically connected cover, infinitely many integral specializations lift to an infinite set of $S$-integral points on its normalized affine model for a fixed finite set of primes $S$. Indeed normalization is finite, and finitely many normalized coordinates satisfy monic equations over the affine coordinate ring after inverting a fixed integer. Away from finitely many singular points the lifts are rational. Geometrically split covers have no branch points and can be handled separately. An identically zero right side cannot supply positive $x$ since $v,c>0$ for positive $t$.

Siegel's theorem implies that the connected cover must have genus zero and at most two geometric points removed at infinity. The two removed points downstairs are conjugate, so either both have two geometric preimages or both ramify. Four preimages contradict the infinity bound. In the ramified case the two infinite ramification points exhaust the Riemann–Hurwitz ramification sum for a degree-two map between curves of genus zero. Thus no finite branch is possible. A positive constant $x$ gives such a branch at $v=-1/x$ because this point is unramified over the $v$-line and is distinct from 3 and 4, the two places where $v=c$. The remaining nonconstant case has equal orders $d$ at the two conjugate poles. For this no-finite-branch hypothesis the earlier unit-equation bound applies without assuming even valuations at those poles. It gives $2d\le56$.

## Independent even-degree calculation

I used the independent Taylor-series method over $\mathbb F_{p^2}$ from the whole-conic review. The separate variables are the coefficients of all three polynomials $f,g,h$. For $d=2$ the bound on $\deg h$ can equal 4, and the polynomial $M^2$ vanishes modulo $M^d$. Keeping all five coefficients of $h$ preserves that extra variable and its contribution to the order-$2d$ equations. The method also keeps the full sets of $g$ and $f$ coefficients. I reconstructed the rational collision factors, reduced them at each prime, and compared all nullities or local-square failures with the checkpoint. The implementation and exact counts are in even.py and even-replay.json. The reconstruction imports the previously reviewed field arithmetic from full-conic-independent/hermite.py.

| Pole orders | Prime | Locally nonsquare | Full-rank matrices | Positive nullity |
|---|---:|---:|---:|---:|
| $4,6,\ldots,28$ | 43 | 0 | 3,328 | 0 |
| $4,6,\ldots,28$ | 47 | 2,496 | 832 | 0 |
| $2$ | 43 | 0 | 237 | 3 |
| $2$ | 47 | 184 | 56 | 0 |
| $2$ | 53 | 184 | 56 | 0 |

At degree two the three lines surviving modulo 43 disappear at each other tested prime. All 240 feasible scalar allocations are thereby excluded. Every even degree through 28 is covered. Combined with the odd-degree replay and the scalar-independent affine root constraints, the five listed functions exhaust the positive-integer case in the theorem. This application of Siegel's theorem establishes a finiteness implication and supplies no explicit bound for the isolated specializations.

A source for the integral-points criterion is Paul Vojta, *Diophantine Approximation and Nevanlinna Theory*, section on integral points on curves. [Lecture notes](https://math.berkeley.edu/~vojta/cime/cime.pdf)

Reviewed source manifest SHA-256 is a55ab92323390391092f8f8674add667d5142d891bc251badba3247f7f3efca3. The corrected theorem note SHA-256 is afe2e270656986acf54399b4775affea7f2fd4966851b0a073b61d6beb888996.
