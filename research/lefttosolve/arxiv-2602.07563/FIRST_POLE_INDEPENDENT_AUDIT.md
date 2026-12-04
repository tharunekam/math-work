# Independent mathematical and exact-arithmetic review of the first-pole bound

I checked the [uniform first-pole argument](uniform-first-pole-neighborhood.md)
against the [row equations](queue-cayley.md) and the
[complementary path law](ALL_BOARD_COMPLEMENT.md). For every integer board
$k\ge2$, $m,n\ge k$ with $(m,n)\ne(k,k)$, its natural numerator is nonzero
on $|1-u|\le1/(5k^2)$ and on $\Re u\le1$, $|1-u|\le1/(4k^2)$. The proof
also gives $|F(u)/J(u)|\ge(2/9)k!/k^k$, with the quotient understood by
continuation at removable singularities. This is a mathematical review
and an independent arithmetic implementation. No new Lean check was run.

## Checks of the proof

* **Choice of orientation.** Write $a=k-i$ and $b=d$. The natural holding
  scales are $mn(k-a-b)/[k(n-a)(m-b)]$ on the symmetric triangle
  $a,b\ge0$, $a+b<k$. Exchanging $m,n$ and $a,b$ leaves their multiset
  invariant, including repeated factors. Thus transposition preserves the
  natural denominator as well as the physical transform. It suffices to
  take $m>k$, also when the other dimension equals $k$.
* **Reference slots.** The first positive hold in row $i$ is bounded by
  $A_i=c_{i,0}$. Every subsequent hold in that row follows a specific
  death and is bounded by $B_d=c_{k,d}$ at the resulting cumulative death
  number $d$. This number strictly increases at deaths, so these assignments
  never compete for a slot. A positive hold gives $d<i\le k$. Any
  unfilled slot is padded with a zero holding. At $n=k$ several $A_i=1$.
  Every pair with actual scale $1$ then has reference $1$ and supplies the
  canceled ratio $1$. If the reference is $1$ and the actual scale is
  smaller, the ratio has zero constant term. These rules allow all
  multiplicities in the positive expansion.
* **Endpoint and comparison rows.** For $d\ge1$ the pivots at $\delta=0$
  are at least $(d/i)(1-i/m)>0$. The zero-degree entry is set to $1$
  before passing to the endpoint. The ratio of adjacent-row majorants
  is exactly the one displayed in the proof, including the zero exterior
  term at $d=i$. The same-row contribution exactly matches
  $(d/i)(1-i/m)W_{i,d}$. The final row at $\delta=0$ therefore attains
  every majorant, giving $W_{k,d}/\sum_eW_{k,e}=\Pr(D=d)$ for
  $D\sim\mathrm{Bin}(k,k/m)$. Multiplying the empty-prefix factor,
  reference complements, and $\sum W=(m/(m-k))^k$ gives $p=k!/k^k$.
  This computation uses the canceled quotient; individual path transforms
  can have poles at that endpoint.
* **Real bound.** The terminal recurrence telescopes even at $d=k$ because
  $\beta_k=0$. In the source sum the bound
  $\prod_{\ell<j}(1+h/\ell)\le j$ holds for $0\le h\le1$ and gives
  $hr/(1-r)=\delta k(k-1)$. The nonnegative coefficients of the tail
  product permit replacing each positive power of $h$ by $h$. The exact
  binomial average of $(k+1)/(D+1)$ bounds the expected tail by
  $1+\delta k(k+1)$. Using a uniform source bound before the expectation
  requires no independence. At $s=1/(3k^2)$, $h=(1/k+1/(m-k))/3\le1/2$.
* **Complex transfer and natural numerator.** For $i<k,d>0$, each
  dimension factor in $c_{i,d}$ is nonincreasing as that dimension
  increases. Its square-board maximum gives the required gap. At $d=0$
  and $i=k$ use the separate endpoint formulas. Thus $1-a\ge1/k^2$ for
  every $a<1$, including padded zero scales. For each paired factor its
  constant $(1-A)/(1-a)$ and weight $(A-a)/(1-a)$ are nonnegative.
  Expanding at the real $s$ therefore bounds the absolute sum of
  nonconstant products after either stated complex comparison. The two
  comparisons give the common upper bound $(1+1/3)^2-1=7/9$ relative
  to the atom. The factors left in the natural numerator have
  $1\le d<i<k$. Each has its zero outside both certified neighborhoods
  by the same gap. This proves nonvanishing even at $\delta=0$. The
  argument for the physical integral restricts to $|u|<1$.
  For $(m,n)=(k,k)$ the normalization by the no-death factor fails.
  The separate [square local-zero result](ALL_RANK_LOCAL_ZERO.md)
  supplies the asserted interior consequence for $k\ge3$, and the
  established rank-two result covers $k=2$.

## Independent arithmetic replay

The [BigInt replay](check_first_pole_atom_barrier.mjs) computes the literal
holding process **backward**. At state $(i,d)$ the conditional future
transform is its holding transform times the sum of its row-departure and
death continuations with probabilities $(m-i)/(m-d)$ and $(i-d)/(m-d)$.
A row departure after row $k$ continues with value one. This evaluation
uses a different direction and state value from the original checker's
forward event masses. A second routine builds the no-death-normalized
rows. At $\delta=0$ only that regular formulation is evaluated.
The replay covers the original integer boards and rational complex test
points and checks the new obstruction at $k=21$.

| Quantity | Independent result |
|---|---:|
| Boards with rank 2 through 7 | 164 |
| Positive scale gaps checked | 2,750 |
| Real normalized checks | 656 |
| Agreements with the backward conditional process at nonzero real arguments | 492 |
| Points on the closed full-disk boundary | 984 |
| Points on the closed right-half-disk boundary | 656 |
| Ceiling of $10^{12}\max f(1/(3k^2))/p$ on the grid | 1,176,405,661,387 |
| Ceiling of $10^{12}\max |f(\delta)/p-1|^2$ on the complex grid | 17,453,605,951 |

These counts and extremal roundings agree with the
[original receipt](UNIFORM_FIRST_POLE_NEIGHBORHOOD_RECEIPT.json).
The grid checks the implementation. The mathematical argument covers
all integer dimensions and the entire stated regions. On actual
near-square boards the [atom comparison fails at distance $2/k^2$](FIRST_POLE_ATOM_BARRIER.md);
the unrestricted disk remains open.
