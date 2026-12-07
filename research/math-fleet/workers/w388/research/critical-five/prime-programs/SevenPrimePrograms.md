# Seven simultaneous prime patterns give a restricted lower slope greater than 0.47

Let $P$ be the fixed primes congruent to 2 or 3 modulo 5. Let $Y_P(x)$ denote the maximum length covered by one residue class for each prime in $P$ up to x. Then

$$\liminf_{x\to\infty}\frac{Y_P(x)}x\ \ge\
\frac{2253774849480}{4779670193041}=0.4715335490\ldots>\frac{47}{100}.$$

This paper deduction uses the published finite-complexity prime-pattern theorem and Pippenger–Spencer edge coloring. The accompanying finite replayer verifies the local admissibility, cofactor lists, interval loads and rational bound. The accompanying pinned Lean 4.33.1 CoreBudget module certifies the total gain and its strict numerical margin. The exact rational replayer verifies the complete finite table. The larger all-parameters Lean module has a separate verification gate. The unrestricted catalog growth problem remains open. The argument extends the affine construction of Richards and the prime-row reassignments archived in [math-work #390](https://github.com/tharunekam/math-work/pull/390). No historical priority assertion is made.

## Signed windows and their costs

Take a fixed $1<b<2$, let $y=bx$, $N=\lfloor(y-2)/5\rfloor$, and consider the sites $5(j-N)+2$, $0\le j\le2N$. Every absolute value has a prime factor in P. Choosing the zero class of the affine form modulo p covers its multiples. External prime sites have magnitude $s\in(x,y]$ and sign fixed by $\pm s\equiv2\pmod5$. Write E for their actual count. Then $E\le((y-x)/2+o(y))/\log y$ by the prime number theorem modulo 5. Every composite is initially covered since $y<2x$.

For each row of the table a payer is a prime p in P with $u<y/p<v$. Write $d_0$ for the first listed signed slope. Choose a signed target $a\equiv2\pmod5$ with $|a-d_0p|<hy$, using a fixed small h. Require all absolute values of $a+(d-d_0)p$ to be prime. The signs are those of d. The corresponding site indices all have the same residue mod p, as $d-d_0$ is divisible by 10. Shrink every payer interval at both boundaries by a fixed small multiple of y before choosing h, then eventually send the margin to zero. This places all targets strictly within the actual finite affine window and above $y/11$.

| $u,v$ | Signed slopes d | Maximum old sites lost | Targets |
| --- | --- | ---: | ---: |
| 5, 11 | 5, −5 | 1 | 2 |
| 15, 19 | 15, 5, −15 | 2 | 3 |
| 20, 29 | 20, 10, −10, −20 | 3 | 4 |
| 35, 41 | 35, 25, 5, −5, −25, −35 | 5 | 6 |
| 45, 50 | 45, 35, 15, 5, −15, −25, −45 | 6 | 7 |
| 50, 59 | 50, 40, 20, 10, −10, −20, −40, −50 | 6 | 8 |
| 59, 61 | 50, 40, 20, 10, −10, −20, −40, −50 | 7 | 8 |

Keep every fixed P-prime through 61 in its initial class. If a moved payer p divides an old site not protected by any such prime, its absolute value is $mp$ with $1\le m<v$, with 5 not dividing m, and without any P-prime dividing m. The possible m below 61 are exactly $1,11,19,29,31,41,59$. Each allowed m produces at most one site, since precisely one sign lies in the chosen class modulo 5. This gives the table's costs. An old target prime that relinquishes its own row is greater than $y/11$ and has only its singleton prime site to protect.

## Prime counts and degree concentration

For each program construct a hypergraph with one payer vertex and one vertex for each target prime. Use a *single common* target vertex for each prime across all programs and a separate copy in the payer role. This makes distinct target occurrences incompatible while allowing an internal target to serve as a payer elsewhere. The allowed target-prime residue class is 2 for positive d and 3 for negative d.

Write $L=\log y$ and let k denote the number of target slopes in a program. The prime variables are p and the signed a. After substituting fixed unit progressions modulo 5, the first moment counts k+1 distinct nonproportional affine forms in two variables on a fixed convex strip. For edges sharing an individual payer or target role, take the shared prime and two independent arm variables. The resulting $2k+1$ forms in three variables have nonproportional linear parts. Within each arm this follows from distinct slopes and between two arms their independent variables have nonzero coefficients. Thus these are fixed finite-complexity systems. The relevant prime-pattern theorem is Green–Tao with its inverse-theorem inputs subsequently supplied by Green, Tao and Ziegler and the Möbius–nilsequence theorem. [Green–Tao, *Linear equations in primes*](https://annals.math.princeton.edu/2010/171-3/p08) · [Green–Tao–Ziegler, *An inverse theorem for the Gowers $U^{s+1}$-norm*](https://annals.math.princeton.edu/2012/176-2/p11) · [Green–Tao, *The Möbius function is strongly orthogonal to nilsequences*](https://annals.math.princeton.edu/2012/175-2/p03)

At primes $\ell\nmid10$ and fixed nonzero payer residue, the forbidden residues for $a/(10p)$ are the negatives of $(d-d_0)/10$. The list misses a residue for each $\ell\le k$ and hence for every prime $\ell\nmid10$. Modulo 2 choose odd a,p. Modulo 5 all prescribed classes are units. The check over $\ell\le k$ is finite since $k\le8$; the replayer tests 3 and 7 when relevant. The linear parts are pairwise independent away from finitely many primes, which gives convergence of the positive singular factor. The same holds for each shared-role configuration. At a fixed prime, condition on the shared value being nonzero. The two arms then have independent free variables. For any nonzero fixed value, homogeneous scaling by a unit gives the same conditional local density. Choosing a target rather than the payer as pivot uses $(p,a)\mapsto (p,\pm(a+(d-d_0)p))$ of determinant ±1. The progression factors at 5 are accounted for by the payer density $\rho_p=1/2$ or recipient density $\rho_d=1/4$. In particular the second-moment coefficient for a given role is the square of the first edge coefficient divided by its vertex-prime density.

More explicitly let $K>0$ be the prime-edge constant for this program and let $l_i(t)$ be the normalized fiber width for role i in the strip. With a bounded piecewise-linear weight w, the incident sum has main term $K(y^2/L^{k+1})\int w l_i$. The sum of squared incident degrees has main term $(K^2/\rho_i)(y^3/L^{2k+1})\int l_i^2$. Weights follow by step approximations. The weighted one-prime count for the square of $l_i$ is asymptotic to $\rho_i(y/L)\int l_i^2$. Expanding the squared differences therefore shows rms errors $o(y/L^k)$ about the predicted degree $(K/\rho_i)(y/L^k)l_i(t)$, averaged over the O(y/L) primes. Prime powers can be discarded since fixing one prime power costs a factor $O(y^{-1/2}\log^{O(1)}y)$ in these fixed systems.

The payer prediction $D_i=4hK y/L^k$ is constant at interior payers. The degree prediction for the d-th target is at most $(2/|d|)D_i$, using the payer-width $2h$ and target-width at most $2h/|d|$. Its normalized support approaches $(|d|/v,|d|/u)$ as $h$ shrinks. For each target sign and each t separated from finitely many interval endpoints the combined load is
$$\sum_{i,d:\,\operatorname{sign}(d)=\sigma,\ |d|/v_i<t<|d|/u_i}2/|d|\ \le\ 2441/3150<1.$$
The replayer sorts all endpoints using exact fractions and checks every intervening interval for each sign. Discard intervals of width $O(h)$ about these finitely many knots. Their incidence loss is $O(h)D_i y/L$ with constants depending only on the program table, by the integrated fiber bounds. For fixed h, remove the exceptional role vertices of degree exceeding their prediction by more than $\delta D_i$. The discarded incidences are $o(D_i y/L)$ by the second moment and Cauchy–Schwarz. First take $y\to\infty$, and then take the margins, h and $\delta$ to zero with h smaller than the margins.

## Simultaneous matching

Independently retain edges of program i with probability $D/D_i$, with $D=\min_iD_i$. Then $D\gg y/L^8$ for fixed strip parameters. Chernoff bounds and a union over $O(y)$ original vertices give a realization in which the maximum degree is at most $(1+O(\delta))D$. The expected retained degree at target vertices is bounded by the load above plus $O(\delta)$, and a payer participates in only its own program. The number of retained edges is $(T-o(y/L)-O(\text{margins}+h)y/L)D$ where T is the total count of payers in the full listed bands. Pairs of distinct vertices have bounded codegree. Two nonproportional forms determine p and a uniquely after choosing a program and roles, of which there are only finitely many.

Pad edges to uniform rank $r=9$ with unique dummy vertices. Let $\Delta$ be the integer maximum degree. A finite regularization makes the minimum-degree assumption in the Pippenger–Spencer theorem exact. Choose a prime $Q>\max(\Delta,r)$. Take disjoint copies of the hypergraph indexed by $i=0,\ldots,r-1$ and $a\in\mathbb F_Q$. For each original vertex v with deficit $e=\Delta-\deg v$, add for every slope $0\le m<e$ and intercept $s\in\mathbb F_Q$ the edge $\{(v,i,s+im):0\le i<r\}$. Each vertex copy now has degree $\Delta$. A pair of vertices in distinct layers based on the same original v determines at most one slope, so all pair codegrees remain bounded. The published hypergraph edge-coloring theorem gives $(1+o(1))\Delta$ colors. Restrict the coloring to one original copy and average the number of original edges per color. One matching covers all but $O(\delta+\text{margins}+h)y/L+o(y/L)$ payers. Since every edge uses exactly one payer, omitting these payers loses at most a constant times this many repair credits. [Pippenger and Spencer, *Asymptotic behavior of the chromatic index for hypergraphs*](https://doi.org/10.1016/0097-3165%2889%2990074-5)

## Repairing every site

Move each matched payer to its single selected residue class. Let J be the number of distinct internal targets, H the number of external targets and C the number of internal targets that are also payers. There are $J-C$ free internal rows. If B is the sum of the selected payers' costs, at most $B-C$ old sites need repair, since each overlapping payer's own prime site is already covered. At most $E-H$ external sites remain. Therefore $J+H-B\ge E$ suffices. Each selected edge contributes exactly its number of targets minus its cost to the left-hand side. Assign the free internal primes one per remaining site.

Writing
$$G=\sum_i(1/u_i-1/v_i)(k_i-c_i)=854766930659/5634437123700,$$
the repair credits are at least $(G/2-o(1))y/L$ in the iterated parameter limits, whereas $E\le((1-1/b)/2+o(1))y/L$. For any fixed $b<1/(1-G)$ choose the parameters with strict slack. The interval length is $(2b/5)x+O(1)$. Taking the supremum gives $(2/5)/(1-G)$ as claimed.
