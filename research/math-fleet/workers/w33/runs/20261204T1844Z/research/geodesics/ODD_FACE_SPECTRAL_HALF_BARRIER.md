# Spectral half-rate bounds for odd-face graphs and controlled even faces

## Status and scope

This is an ordinary finite linear-algebra proof, independently reviewed
within this research run. It is not yet a Lean certificate. No novelty
claim is made. Its hypotheses are stronger than square-freeness, so it
does not establish the unrestricted Erdős86 theorem.

The classical signed-cube identity underlying the argument is documented
in Hao Huang, *Induced subgraphs of hypercubes and a proof of the
Sensitivity Conjecture*, Annals of Mathematics190(2019),949–955,
Lemma2.2, DOI10.4007/annals.2019.190.3.6:
https://annals.math.princeton.edu/wp-content/uploads/annals-v190-n3-p06-s.pdf
That lemma proves the canonical signed matrix has square nI. Below, direct
two-path cancellation proves the same identity for every odd-face signing;
the geodesic application and quantitative bounds are derived explicitly.

## 1. Definitions

Let n>=1 and let G be a spanning subgraph of Q_n. Fix an antipodal starting
pair, and complement coordinates so that its endpoints are the empty set
and [n]. Let P(G) count retained increasing paths between them. These paths
are in bijection with the retained coordinate permutations among n! choices.

Define a real symmetric matrix S on all cube vertices by

    S_xy = +1  if xy is a retained cube edge,
           -1  if xy is an omitted cube edge,
            0  otherwise.

Call a coordinate square odd or even according to the parity of its number
of retained edges. An odd square has sign product-1. A graph with every
square odd is automatically square-free. The estimates for a graph with
some even squares below do not require square-freeness separately.

Write V_r for the rank-r layer. Let U_r be the unsigned cube matrix from
real column vectors on V_r to vectors on V_(r+1), with entry1 for inclusion
by one coordinate. Let S_r be the corresponding block of S. The retained
raising matrix is

    B_r=(U_r+S_r)/2.

The scalar P(G) is the sole entry of B_(n-1)...B_0 between the one-dimensional
endpoint layers. All norms below are Euclidean operator norms.

## 2. Exact odd-face identity

The diagonal entries of S² equal n: each vertex has n signed incident
edges, each of square1. Distinct vertices have a common cube neighbor only
when their distance is2. Such a pair has exactly two common neighbors,
the other corners of its unique coordinate square. On an odd square the
two products of signs along these length-two paths are opposite. Their
contributions cancel. Therefore

    S²=nI,  and ||S||=sqrt(n).                           (1)

In particular every rectangular rank block S_r has norm at most sqrt(n).
This proof applies to arbitrary odd-face signings without requiring a
classification of vertex gauge transformations.

## 3. Rank-by-rank path estimate

For any vector v on V_r, Cauchy-Schwarz in each incoming sum gives

    ||U_r v||²
       <=(r+1) sum_{T in V_(r+1)} sum_{x in T} v_(T\{x})²
       =(r+1)(n-r)||v||².

Equality holds for a constant vector, so

    ||U_r||=sqrt((r+1)(n-r))=:a_r.

If L is any upper bound for every ||S_r||, the triangle inequality and
submultiplicativity give

    P(G) <= product_r (a_r+L)/2
          =2^(-n)n! product_{r=0}^{n-1}(1+L/a_r),        (2)

because product_r a_r=n!. No regularity of retained degrees is assumed.

There is a uniform elementary bound

    sum_{r=0}^{n-1} 1/sqrt((r+1)(n-r)) <=4.              (3)

To see this, put m=ceil(n/2), pair k with n+1-k, and overcount a possible
central term. For1<=k<=m, n+1-k>=m. The sum is at most
2/sqrt(m) times sum_(k=1)^m k^(-1/2), which is at most4. The last estimate
follows by summing
1/sqrt(k)<=2(sqrt(k)-sqrt(k-1)).

Using log(1+x)<=x in (2),

    P(G)/n! <=2^(-n)exp(4L).                            (4)

For odd-face graphs, (1) permits L=sqrt(n), giving the explicit finite bound

    P(G)/n! <=2^(-n)exp(4sqrt(n)).                       (5)

Thus every sequence of odd-face graphs has maximum-antipodal-pair
geodesic rate at most1/2. Complementing coordinates preserves oddness, so
the estimate is uniform over the starting pair. Bounds above1 at small n
are simply uninformative; no sharp finite maximum is asserted.

## 4. Uniform control of even faces

Let E_x be the number of even coordinate squares containing vertex x, and
put E=max_x E_x. The off-diagonal entries of S² are still supported at
distance2. They are zero on odd squares and have magnitude2 on even
squares. Therefore every absolute row sum of S² is at most n+2E.

Since S² is symmetric, the inequality2|ab|<=a²+b² proves directly that

    ||S v||² = v^T S²v <=(n+2E)||v||².

Hence (2)–(4) hold with L=sqrt(n+2E), and

    P(G)/n! <=2^(-n)exp(4sqrt(n+2E)).                    (6)

In particular, E=o(n²) implies maximum-pair geodesic rate at most1/2.
This is a quantitative sufficient condition; square-freeness alone has
not been shown to imply it.

The same bound on ||S|| gives the density estimate

    |density(G)-1/2| <=sqrt(n+2E)/(2n).                  (7)

Indeed, the Rayleigh quotient of S at the all-ones vector is
n(2density(G)-1). For E=0 this recovers the classical signed-cube density
bound1/2+1/(2sqrt(n)). No new universal cube-density bound is claimed.

## 5. A sharper bound using only middle-corner even faces

The preceding uniform maximum can be unnecessarily large. Relative to the
chosen starting pair, let Delta_r be the maximum over x in V_r of the
number of even squares on which x is a middle-rank corner. Such a square
uses one coordinate present in x and one absent from x. Thus
0<=Delta_r<=r(n-r), and Delta_0=Delta_n=0.

The rank-r principal block of S² is

    S_r^T S_r + S_(r-1) S_(r-1)^T,

with missing endpoint blocks interpreted as zero. Its diagonal is nI, and
its absolute off-diagonal row sums are at most2Delta_r. Both displayed
summands are positive semidefinite. Applying the same quadratic-form
argument on ranks r and r+1 therefore gives

    ||S_r||² <=n+2min(Delta_r,Delta_(r+1)).

Also ||S_r||<=a_r, since its entrywise absolute value is U_r and
|S_r v|<=U_r|v| pointwise. Consequently (2) improves to

    P(G)/n! <=2^(-n) product_r (1+ell_r/a_r),            (8)

    ell_r=min(a_r,sqrt(n+2min(Delta_r,Delta_(r+1)))).

Every factor in the product is at most2. In particular, a sublinear number
of exceptional ranks contributes at most a subexponential factor even if
the exceptions lie near the endpoints.

## 6. An averaged rank condition

For a sequence of oriented cube graphs, suppose

    (1/n) sum_{r=0}^{n-1} min(Delta_r,Delta_(r+1))=o(n²). (9)

Then (8) again gives geodesic rate at most1/2. Fix any epsilon in(0,1/2).
There are at most2epsilon*n+2 endpoint ranks outside
epsilon*n<=r+1<=(1-epsilon)n; each contributes at most log2 to the logarithm
of the product. On the remaining ranks a_r is at least a positive constant
depending only on epsilon times n. Cauchy-Schwarz gives

    sum_r sqrt(n+2min(Delta_r,Delta_(r+1)))
       <=n sqrt(n+2 average_r min(Delta_r,Delta_(r+1))).

After division by the central a_r lower bound, (9) makes the central
logarithmic contribution o(n). Divide the total logarithm by n, take a
limsup, and then let epsilon tend to zero. This proves the asserted rate.

Thus a proposed fixed-root construction with exponential rate strictly
above1/2 must violate this averaged central-rank control. The condition
involves maxima within layers and cannot be replaced without proof by an
ordinary average of square counts over the whole cube.

## 7. Remaining gap

An arbitrary square-free cube graph may have many even squares. No
normalization has been proved that gives (6) or (9) while preserving the
relevant extremal quantity. The signed square-defect scalar D=a0-aopp
controls the Rayleigh expression at the all-ones vector, whereas the path
argument uses rank-block operator norms. Cancellation in the former does
not by itself supply the latter bounds. Establishing a valid bridge, or
finding an obstruction to it, remains part of the unrestricted research.
