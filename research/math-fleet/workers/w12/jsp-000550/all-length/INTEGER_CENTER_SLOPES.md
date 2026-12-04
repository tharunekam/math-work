# Every integer center ratio is impossible

**Theorem.** Let $k>0$, $n\ge0$ and $m\ge n+k$. If
$(2m+k+1)/(2n+k+1)$ is an integer, the two length-$k$ intervals have
different least common multiples. This statement has no bound on either
center or on the interval length.

We use two classical explicit prime estimates. Nagura's theorem puts a
prime strictly between $u$ and $6u/5$ for $u>25$; the endpoint $u=25$
can use the prime 29. Rosser and Schoenfeld, Theorem 12, give
$\psi(u)<1.03883u$ for all positive $u$. In particular, writing
$\lambda_t=\operatorname{lcm}(1,\ldots,t)$, one has
$\lambda_t=\exp(\psi(t))<3^t$. The numerical comparison follows for
example from $\log 3>1+1/12>1.03883$ by the positive power series of
$\log((1+z)/(1-z))$ at $z=1/2$.

For $k=1$ the LCMs are $n+1<m+1$. For $k\ge2$ the classical defect
reduction gives a reduced ratio $b/a$ for the increasing interval
products, with $ab\mid\lambda_k/k$. Write $r$ for the ratio of the
positive centers. Paired positive and negative offsets give
$r<(b/a)^{1/k}\le(\lambda_k/k)^{1/k}<3$, as in SCALE_WINDOW.md.
Thus the only possible integral value is $r=2$. At even $k$ both doubled
centers are odd and their quotient cannot be 2.

It remains to exclude $k=2h+1$ odd with $h\ge1$, $x=n+h+1$ and
$y=m+h+1=2x$. The two blocks have entries $x+i$ and $2x+j$ with
$-h\le i,j\le h$. Their gap is $m-n=x$, so disjointness gives
$x\ge2h+1$.

Select any $h$ consecutive odd entries of the later block. They form an
arithmetic progression $t_s=t_0+2s$, $0\le s<h$. Such a progression
exists because there are at least $h$ odd entries among $2h+1$
consecutive integers. If the original two LCMs were equal, every prime
power dividing a selected entry $2x+j$ would divide some earlier entry
$x+i$. It would then divide $j-2i$, an odd nonzero integer of absolute
value at most $3h$. Therefore the LCM $A$ of the selected entries divides
the odd part $U$ of $\lambda_{3h}$.

Let $B$ be the odd part of $(h-1)!$. Then $(\prod_s t_s)/A$ divides $B$.
In fact for each odd prime $\ell$ choose an index $s_0$ at which
$v_\ell(t_s)$ is maximal. For $s\ne s_0$,
$v_\ell(t_s)\le v_\ell(t_s-t_{s_0})=v_\ell(s-s_0)$. The product of the
nonzero absolute index differences is $s_0!(h-1-s_0)!$, a divisor of
$(h-1)!$. All the selected terms are odd.

For $1\le h\le7$, $t_s\ge2x-h>3h$. The comparisons in the following
table give $\prod_s t_s>(3h)^h\ge B U$, contradicting $A\mid U$.
The entries are reproducible with integer_slope_controls_v2.py.

| $h$ | $B$ | $U$ | $(3h)^h$ |
|---:|---:|---:|---:|
| 1 | 1 | 3 | 3 |
| 2 | 1 | 15 | 36 |
| 3 | 1 | 315 | 729 |
| 4 | 3 | 3,465 | 20,736 |
| 5 | 3 | 45,045 | 759,375 |
| 6 | 15 | 765,765 | 34,012,224 |
| 7 | 45 | 14,549,535 | 1,801,088,541 |

For $h\ge8$, $m=2x-h-1\ge3h+1\ge25$. If $m\le5k$, Nagura's prime
lies in the later block and is larger than every earlier entry. This
contradicts equal LCMs. Hence $m>5k$ and each $t_s>10h$.

The arithmetic-geometric mean inequality gives
$(h-1)!\le(h/2)^{h-1}$. Also
$v_2((h-1)!)\ge\lfloor(h-1)/2\rfloor\ge(h-2)/2$. Consequently
$$
 A\ge\frac{\prod_s t_s}{B}>
 (10h)^h\,(2/h)^{h-1}\,2^{(h-2)/2}
 =\frac h4(20\sqrt2)^h.
$$
But $A\le U\le\lambda_{3h}<27^h$, and $h/4\ge2$ and $20\sqrt2>27$
because $800>729$. This contradiction completes the proof.

The published interval-LCM reduction also records the bounds
$\alpha<3$ and $m>5k$ in its global restrictions. The argument above
checks the latter directly in the range in which it is used.

* J. Nagura, *On the interval containing at least one prime number*,
  Proc. Japan Acad. 28 (1952), 177–181.
  https://doi.org/10.3792/pja/1195570997
* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some
  functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94,
  Theorem 12 on p. 71. https://doi.org/10.1215/ijm/1255631807
* P. Danesh and R. Bianchetti, *Prime-Power Transport and a Three-Site
  Reduction*, IJMTT 72(9) (2026), 1–33, equations (5), (186) and
  Proposition 22. https://ijmttjournal.org/archive/IJMTT-V72I9P101
