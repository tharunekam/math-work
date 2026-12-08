# Three-row conic completion for MSE-3099983

These are paper arguments and exact rational computations. The companion Lean seven-square-test theorem is maintained separately by the parent project. This packet produced no five-by-five witness.

## Recovering both new columns from a strict three-by-three

Let three distinct rational rows $r_i$ and three distinct columns $c_j$ have nine nonzero square sums. Put $G=\prod_i(X-r_i)=X^3-s_1X^2+s_2 X-s_3$, $F=\prod_j(X+c_j)$ and choose rational $M_i$ with $M_i^2=F(r_i)$. For $u\ne0$ and $v\in\mathbb Q$, set
$$w=\frac{1-(v+u s_1)^2+u^2s_2}{2u},\qquad L=uX^2+vX+w.$$
Then $U=L^2\bmod G$ is a monic quadratic: its $X^2$ coefficient is $(v+us_1)^2-u^2s_2+2uw$. Interpolate the degree-at-most-two polynomial $g(r_i)=M_iL(r_i)$. The polynomial $V=(FU-g^2)/G$ is monic quadratic since its numerator vanishes at the three distinct rows. If $U=(X+C)(X+D)$ and $V=(X-R)(X-S)$, the square-sum test on the five proposed rows and columns is exact. Of these candidates, a full witness requires five distinct labels on each side.

Conversely, suppose such a monic $U$ with $C\ne D$ and a quadratic-or-lower $g$ satisfy $FU-g^2=GV$. Interpolation at $r_i$ of $g(r_i)/M_i$ determines $L$ with $U=L^2\bmod G$. A linear or constant $L$ would give $U=L^2$, incompatible with distinct columns. Thus $u\ne0$, recovering the formula for $w$. This parameterization is complete for the conic identity on a strict starter, independently of parameter height.

Change coordinates so the old rows are $0,\lambda,1$ with $0<\lambda<1$. Write $H=r_3-r_1$, normalized columns $(c_j+r_1)/H$, and normalized rows $(r_i-r_1)/H$; a normalized sum must be multiplied by $H$ before testing its rational square. Write $\alpha=[X^2]L$ and $\beta=[X]L+(1+\lambda)\alpha$ in these coordinates. Then $w=(1-\beta^2+\alpha^2\lambda)/(2\alpha)$, $k=\beta-\alpha\lambda$, and $U=X^2+(k^2+2kw-1)X+w^2$. The discriminant is
$$\alpha^2\Delta_U=(\beta^2-1)((\beta-\alpha\lambda)^2-1)((\beta-\alpha)^2-1).$$
Indeed, $\Delta_U=(k^2-1)((k+2w)^2-1)$ and $k+2w=(1+\alpha\beta-\beta^2)/\alpha$.

## The sole genus-zero fixed-parameter family cannot supply two columns

For fixed $\alpha\ne0$, the six branch values in $\beta$ are $\alpha r_i\pm1$. Distinct centers coincide across signs exactly when $|\alpha|$ times the gap between their rows is 2. Two ties require two equal gaps. In the normalized chart this forces $\lambda=1/2$ and $|\alpha|=4$. After removing square factors, the other fixed-$\alpha$ fibers are double covers with four or six simple branch points (genus one or two). The discussion concerns distinct new columns and thus $\Delta_U\ne0$.

The change $(\alpha,\beta)\mapsto(-\alpha,-\beta)$ negates $L$ and preserves $U$. Take $\alpha=4$. The sextic factors as $(\beta+1)(\beta-1)^2(\beta-3)^2(\beta-5)$. A nonzero square discriminant requires $(\beta+1)(\beta-5)$ a square, so $\beta=2+3(t+t^{-1})/2$ for $t\in\mathbb Q^\times$. This follows from $(\beta-2)^2-y^2=9$. Write $m=3t^2-2t+3$ and $p=3t^2+2t+3$. In an appropriate order, the two normalized new columns have the following entries after adding the three normalized rows:

| Row | Column 1, multiplied by $-32t^3$ | Column 2, multiplied by $-32t$ |
|---|---|---|
| $0$ | $(t+3)^2 m$ | $(3t+1)^2 m$ |
| $1/2$ | $3(t^2+3)^2$ | $3(3t^2+1)^2$ |
| $1$ | $(t-3)^2p$ | $(3t-1)^2p$ |

The unscaled entries have one common physical multiplier $H$. At each outer row at least one displayed square prefactor is nonzero. Dividing that column's outer entry by its nonzero middle entry shows that $m/3$ and $p/3$ would both be rational squares. Then $(t-1)^2,m/3,p/3,(t+1)^2$ would be four rational squares in arithmetic progression with nonzero difference $4t/3$. Fermat's four-squares theorem excludes this. The result excludes the entire genus-zero fiber for every positive physical scale, including possible zero cells. An elementary proof of the external theorem appears in Keith Conrad, [Arithmetic Progressions of Four Squares](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf).

## Finitely many columns when a new row contains a zero

Start with any strict three-by-four. Put $A_i=\sqrt{\prod_{j=1}^4(r_i+c_j)}$ and $d_i=\prod_{k\ne i}(r_i-r_k)$. Seek a square fifth column $x$ and a quadratic-or-lower conic interpolant through the three old rows. If one of its two residual rows contains a zero, that row is minus a column. For the new column to introduce two distinct new rows, $-x$ must differ from all three old rows whenever $-x$ is that residual root.

1. Suppose the residual is $-x$. Then $g=(X+x)L_1$ for a linear-or-constant $L_1$. Its three values are $\pm A_i/\sqrt{r_i+x}$; zero square roots here would repeat an old row. Put $K_i=A_i/d_i$ and $s_i=x+r_i$. The coefficient of $X^2$ of the interpolant vanishes, giving a signed sum $\sum \pm K_i/\sqrt{s_i}=0$. Consequently
$$[K_3^2s_1s_2-K_1^2s_2s_3-K_2^2s_1s_3]^2-4K_1^2K_2^2s_1s_2s_3^2=0.$$
The quartic has nonzero value at $x=-r_1$ since all $K_i$ and row differences are nonzero.
2. Suppose the residual is $-b$ for one of the four old columns $b$. Now $g=(X+b)L_1$. Set $K_i=A_i/[d_i(r_i+b)]$. The corresponding relation is $\sum\pm K_i\sqrt{s_i}=0$, including zero square roots. It implies
$$[K_3^2s_3-K_1^2s_1-K_2^2s_2]^2-4K_1^2K_2^2s_1s_2=0.$$
This polynomial has degree at most two. It cannot vanish identically because $s_1s_2$ has two distinct simple roots and is not a polynomial square.

There are therefore at most twelve candidate rational values $x$ before sign, square and distinctness tests. This all-height bound applies only to completions satisfying the conic identity with a zero in a new row. For surviving roots the code reconstructs the signed linear interpolant, determines the remaining root by the $X^4$ coefficient, and directly checks all 25 entries.

## Constructing the double-residual subfamily

For a strict three-by-four put $E(X)=\prod_i(X+r_i)$, $y_j=\pm\sqrt{E(c_j)}$, $d_j=\prod_{l\ne j}(c_j-c_l)$, $D=\sum_j y_j/d_j$ and $N=\sum_j c_j y_j/d_j$. For $D\ne0$ let $R=-N/D$. The points $(c_j,(c_j+R)y_j)$ determine a single polynomial $A$ of degree at most two because the cubic coefficient of their interpolant is zero. For $a_2=[X^2]A$,
$$E(X)(X+R)^2-A(X)^2=\prod_{j=1}^4(X-c_j)(X-c_5),\quad c_5=a_2^2-\sum_i r_i-2R-\sum_j c_j.$$
Substitution $X=-Y$ gives the original conic identity $F_5(Y)-A(-Y)^2=G(Y)(Y-R)^2$. At $X=-r_i$, evaluation gives $A(-r_i)^2=(r_i+c_5)\prod_{j=1}^4(r_i+c_j)$. Consequently all three old rows are squares on $c_5$. If $D=0$, the $y_j$ themselves interpolate by a quadratic. If also $N=0$, this quadratic would be linear or constant and its square would agree with the monic cubic $E$ at four distinct rational arguments, impossible. Thus this construction loses no finite $R$ in the sign sector when $D=0$. Each constructed fifth column can be retested with the other conic signs for two distinct residual rows. Degenerate $c_5=c_j$ and previously retained $c_5$ are excluded in the generated search.

## Reproducible calculations

Run the commands in `replay.sh` from the project root. All results are exact; timings are observations. Each chart count is a labeled occurrence in its designated corpus and orientation. Affine isomorphism classes have not been globally deduplicated across starter families or campaigns. The primitive and elliptic AP passes explicitly exclude common five-subsets inside each family. The smaller 14-column quartic pilot is contained in the 20-column run. Hashes cover the stationary source and evidence bytes in `sha256.txt`.

| Exact run | Chart occurrences | Signed interpolants | Rationally split residuals | Best new residual |
|---|---:|---:|---:|---|
| Primitive AP rank families, Euclid parameter $m\le4500$, squarefree area $h\le10^8$ | 3,226 | 12,904 | 189 double | zero of five square sums |
| First eight AP families, pair sums, height-ordered cap 28, at least one added column | 765,820 | 3,063,280 | 41,580 double | zero of five |
| 32 irregular row triples, at least one added elliptic-sum column, cap 20 | 496,096 | 1,984,384 | 17,346 double | zero of five |
| Four-point pole construction from first seven irregular columns, fifth outside the retained 20 | 7,459 | 29,836 | 7,459 forced double | zero of five |

The parameter-box survey used all reduced rationals with numerator magnitude and denominator at most 8, $\alpha\ne0$. On eight marked starters, its 59,856 parameter pairs gave 2,384 rational splits of $U$, all degenerate as five distinct columns. Separate reverse controls recovered the two omitted genuine columns, four sign choices each, on all eight original proper four-by-fives. For example catalogue chart 6 has rows $(0,16594560,137675520,1202947200)$ and columns $(18974736,33489369,124634896,290566116,573506704)$. Its twenty integer roots are:

|  | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Row 1 | 4356 | 5787 | 11164 | 17046 | 23948 |
| Row 2 | 5964 | 7077 | 11884 | 17526 | 24292 |
| Row 3 | 12516 | 13083 | 16196 | 20694 | 26668 |
| Row 4 | 34956 | 35163 | 36436 | 38646 | 42148 |

Chart 6 is an existing positive control. The new computations did not produce a distinct proper four-by-five on these conic residuals. `verify.py` independently divides all 12,904 primitive quintics with rational polynomial long division and reproduces the original 189 split records' SHA-256 `d8031202ce00b9b9e2efb20fc95fc8ac57099d00248f9bc822cdca7350a61f46`. It checks the 160 original control cells and 32 reverse-interpolation parameters by substitution. `symbolic_controls.py` checks the full sextic discriminant, six cell factorizations, nonconstant progression, and sign eliminant by polynomial identities.

The five branch eliminants per starter were exhausted over 154,880 irregular three-by-fours and 161,735 AP three-by-fours, without a height bound on the new column. Of the 316,615 quartics, 274,765 had a local prime ruling out projective rational roots and 41,850 went to exact rational-root factorization. The 42,328 resulting rational root occurrences all repeated existing columns. Across the 1,266,460 marked-branch quadratics, 84,658 rational root occurrences included 42,328 existing columns. No remaining parameter supplied three rational squares in the proposed fifth column.
