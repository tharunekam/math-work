# A finite horizon for the dyadic Sidon blocks in Erdős 39

The block conditions in $\mathrm{R2.H1.R1.H1}$ hold simultaneously for all integer
scales $0\leq j\leq 76$. In particular, the last dyadic interval supports a block of
45,180,459 points in this joint construction. This is a finite existence result.

The target asks for Sidon sets $B_j\subseteq[2^j,2^{j+1})$ whose positive differences
are disjoint between distinct blocks and with $2^j\leq |B_j|^2(j+2)^4$. Define
$k_j$ to be the least positive integer satisfying this size inequality.
Write $D_j=\sum_{i<j}\binom{k_i}{2}$. If the previous blocks have exactly their
target sizes, $D_j$ is the number of forbidden positive differences. This count
uses injectivity of positive differences within a Sidon block and disjointness
between earlier blocks.

## A greedy scan of one interval

Let $D$ be a set of forbidden positive differences, and scan an interval of $L$
consecutive integers in increasing order. Insert a candidate $x$ precisely when all
differences $x-a$ to currently selected points avoid $D$ and the set of positive
differences already realized within the block. The new differences are mutually
distinct because $x$ is fixed and each $a$ is distinct. The accepted set thus
remains Sidon and continues to avoid $D$.

Suppose a complete scan accepts $r$ points. Every skipped point has a witness among
the final accepted points, each witness having been accepted before it was used.

* A collision with $D$ has the form $x=a+d$, with $d\in D$. This accounts for at most
  $r|D|$ skipped integers.
* An internal collision has the form $x-a=b-c$ with $c<b$. Since $x>b$, also $a>c$.
  If $a=b$, the larger point in the pair is repeated and $x=2a-c$.
  There are at most $\binom r2$ such values.
* Otherwise $a,b,c$ are distinct. Their smallest member must be $c$, and their other
  two members play symmetric roles in $x=a+b-c$. Each unordered triple accounts
  for at most one skipped point, hence at most $\binom r3$ altogether.

Including the $r$ accepted points gives

$$
L\leq G(r,|D|),\qquad
G(r,d)=r+rd+\binom r2+\binom r3.
$$

The count is cumulative across the whole scan. Since $G$ is nondecreasing in $r$,
$G(k-1,|D|)<L$ guarantees $k$ accepted points. Stop at the $k$th point.
This needs no hypothesis about the positions of earlier blocks inside their intervals.

## Checking the registered envelope

Apply the argument in increasing order of $j$ with $L=2^j$, $k=k_j$, and $d=D_j$.
The check uses the exact formula

$$
k_j=1+\operatorname{isqrt}\!\left(\left\lfloor
\frac{2^j-1}{(j+2)^4}\right\rfloor\right).
$$

The checker verifies the defining pair of integer inequalities for each $k_j$
and accumulates the forbidden-difference count without constructing the large blocks.

| Scale $j$ | $k_j$ | $D_j$ | $G(k_j-1,D_j)$ | $2^j$ |
|---:|---:|---:|---:|---:|
| 75 | 32,782,600 | 599,322,603,136,902 | 25,519,255,855,976,475,365,097 | 37,778,931,862,957,161,709,568 |
| 76 | 45,180,459 | 1,136,672,018,125,602 | 66,726,309,793,657,222,308,083 | 75,557,863,725,914,323,419,136 |
| 77 | 62,287,465 | 2,157,308,933,260,713 | 174,649,707,319,902,977,800,276 | 151,115,727,451,828,646,838,272 |

The sufficient inequality passes through scale 76 and first fails at scale 77.
Since $k_j$ grows on the scale $2^{j/2}/j^2$, the cubic term in $G$ alone eventually
exceeds the interval length. Extending the argument to every scale requires additional
control of the rejected values. Neither the existence of the scale-77 block nor
the infinite target is decided by the failed inequality.

The companion Python script uses standard-library integer arithmetic. It also tests
the witness classification on 128 actual short scans. These finite computations
verify the numeric inequalities and exercise the combinatorial argument.
