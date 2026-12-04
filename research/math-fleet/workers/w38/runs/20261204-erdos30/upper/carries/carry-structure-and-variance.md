# Erdos30: carry structure and an exact positional-variance identity

Date: 2026-12-04. Research lane: upstream_cleanup, supporting w38.

**Status:** Ordinary finite-combinatorial proofs and reproducible finite verification.
These statements do not prove or disprove the full Erdos30 target. No Lean verification,
official checker result, upstream submission, or global novelty claim is made here.

## 1. Setup

Let A={0=a_0<a_1<...<a_(k-1)=D} be an integer Sidon set, k>=2.
Thus all positive differences a_j-a_i (i<j) are distinct. Set

- m=k(k-1)/2;
- M=2m+1=k(k-1)+1;
- assume D<M;
- S={a_j-a_i : i<j};
- C={s in {1,...,m} : s and M-s both belong to S};
- H={s in {1,...,m} : neither s nor M-s belongs to S}.

The pairs {s,M-s} partition {1,...,M-1}, and |S|=m, so |C|=|H|=r.
All unordered pair sums a_i+a_j, allowing i=j, are also distinct.

A **carry** is a pair of unordered pairs P,Q of marks, with repetition within
each pair allowed, such that sum(Q)-sum(P)=M. Write q_3,q_4 for the numbers
whose supports contain respectively three and four distinct marks.

## 2. Carries retain endpoint information

### Proposition 1: separation and exact collision count

Every carry has three or four distinct marks. Moreover every mark in P is
strictly smaller than every mark in Q. Finally,

    r = 2*q_4 + q_3.

Proof. The two pairs cannot share a mark, since canceling it would give a
difference M between marks, contrary to D<M. If both pairs were doubles,
M would be even. Hence the support has size three or four. Order the pairs
as P={x_1<=x_2}, Q={y_1<=y_2}. If x_2>=y_1, then
M=(y_2-x_1)+(y_1-x_2)<=D, a contradiction. Thus x_2<y_1.

A complementary pair of positive differences is represented uniquely as
b-a and d-c with (b-a)+(d-c)=M. It gives exactly the carry
{a,c}->{b,d}. Conversely a carry with four distinct marks gives the two
matchings

    {(y_1-x_1),(y_2-x_2)}
    {(y_2-x_1),(y_1-x_2)}.

All four differences are distinct by the Sidon property. If one pair in the
carry is doubled, the two matchings coincide and give just one complementary
pair. Every complementary pair determines its carry uniquely, proving the count.

### Proposition 2: two different carry supports share at most two marks

Fix three distinct marks u<v<w. Any carry containing all three has a fourth
mark z in A, possibly repeating u or w. The difference between the sum of
the largest two and the sum of the smallest two of the multiset {u,v,w,z} is

    (w-u) + |z-v|.

By Proposition 1 this expression equals M. If two different carries contained
u,v,w, their fourth marks z!=z' would satisfy |z-v|=|z'-v|, hence
z+z'=2v. This is a nontrivial three-term arithmetic progression in A,
contradicting Sidon uniqueness of unordered pair sums.

Consequently the carry supports form a packing of triples:

    4*q_4 + q_3 <= binomial(k,3).

This bound is structural; on its own it is weaker than available quadratic
bounds for r.

### Proposition 3: each mark is doubled in at most one carry

For a fixed mark a, a carry containing the double {a,a} must pair its sum 2a
with 2a+M or 2a-M. There is at most one unordered pair for each sum. Both
possibilities cannot occur together, because all pair sums lie in [0,2D],
whose width is strictly less than 2M. Thus q_3<=k. In particular, odd r
forces a carry with a repeated mark (a cyclic three-term progression).

## 3. Exact positional-variance identity

Define rational numbers

    u_i = a_i - i*M/k,       u_bar = (1/k)*sum_i u_i,
    V = sum_i (u_i-u_bar)^2,
    Q = sum_{h in H} h*(M-h) - sum_{c in C} c*(M-c).

Then the following equality holds exactly:

    k*V = (k-1)^3*M/12 + Q.                         (1)

### Proof by the directed cyclic differences

Let E be the sum of squared residues in {1,...,M-1} of every ordered nonzero
difference of marks. A positive difference d contributes d^2+(M-d)^2.
The residue profile contains every nonzero residue once, together with one
extra copy of each doubled antipodal pair and with every empty antipodal
pair removed. Since d^2+(M-d)^2=M^2-2*d*(M-d),

    E = M*(M-1)*(2*M-1)/6 + 2*Q.                   (2)

Independently, writing S_a=sum_i a_i,

    sum_{i<j}(a_j-a_i)^2 = k*sum_i a_i^2 - S_a^2,
    sum_{i<j}(a_j-a_i) = sum_i (2*i-k+1)*a_i.

Therefore

    E = 2*k*sum_i a_i^2 - 2*S_a^2
        -2*M*sum_i(2*i-k+1)*a_i + M^2*k*(k-1)/2.

Complete the square using u_i=a_i-i*M/k, together with the ordinary formulas
for sum_i i and sum_i i^2. This gives

    E = 2*k*V + M^2*(k-1)*(2*k-1)/6.               (3)

Equate (2) and (3) and substitute M=k^2-k+1. The remaining constant simplifies
to (k-1)^3*M/6 before division by two, yielding (1).

### Exact integer form used by the verifier

Put b_i=k*a_i-i*M. Then (1) is equivalent to

    12*(k*sum_i b_i^2 - (sum_i b_i)^2)
      = k^2*(k-1)^3*M + 12*k^2*Q.                  (4)

Thus the computation uses integer arithmetic only.

### Consequences and limits

If r=0, A is a perfect cyclic difference set and

    V = (k-1)^3*M/(12*k).

So these sets have an exactly prescribed squared deviation from equal cyclic
spacing. More generally, since s*(M-s) lies between 2m and m*(m+1) for
1<=s<=m, and |C|=|H|=r,

    |k*V - (k-1)^3*M/12| <= r*m*(m-1).             (5)

Neither (1) nor (5) alone yields the required g=M-D=O(k^(1+epsilon)).
In particular r=0 leaves the nontrivial problem of controlling the largest
gap of a perfect difference set. This identity couples the actual ordered
marks to the positions of the profile defects; it is stronger information
than positivity of that profile alone, but is only a necessary constraint.

## 4. Two finite corrections / obstructions

### Corrected five-mark example

For A={0,1,4,9,11}, M=21,

    S={1,2,3,4,5,7,8,9,10,11},
    C={10}, H={6}.

The unique carry is {0,1}->{11,11}; hence q_3=1,q_4=0,r=1.
The absent pair is {6,15}, not {5,16}. In particular 9-4=5.
For this example Q=-20 and V=92/5=18.4. Equation (4) has both sides 27600.
The previously observed failure of extending {0,1,4,9} modulo 21 is unaffected.

### All collision intervals need not have a common point

This strengthening of the known common-core statement for the long intervals
is false. For A={0,1,10,12}, M=13, complementary pairs are
1+12=13 and 2+11=13. Their short intervals [0,1] and [10,12] are disjoint.

The obstruction is not confined to g=1. For

    A={0,1,3,7,12,20,30,44}, k=8, M=57, g=13,

one complementary pair is 20+37=57, with intervals [0,20] and [7,44],
and another is 14+43=57, with intervals [30,44] and [1,44].
The intervals [0,20] and [30,44] are disjoint. The original statement about
only intervals of length greater than M/2 is not contradicted.

## 5. Finite verification

carry_verifier.py enumerates every translated integer Sidon ruler with the
listed cardinality and maximum span. It checks the separation and support
claims, the carry count, the at-most-two-mark intersection claim, uniqueness
of doubled marks, and exact integer identity (4). These checks supplement
the proofs; they are not the proof of a universal assertion.

| k | maximum span | rulers checked | largest r |
|---|---:|---:|---:|
| 3 | 6 | 12 | 1 |
| 4 | 12 | 114 | 2 |
| 5 | 20 | 1214 | 4 |
| 6 | 30 | 13212 | 6 |
| 7 | 42 | 136106 | 9 |
| 8 | 45 | 26458 | 9 |

Total: 177116 rulers. The ranges for k=3,...,7 cover every possible D<M;
the k=8 range is only D<=45. No root counterexample or asymptotic inference
is drawn from these finite ranges.

Command: python3 carry_verifier.py
Actual process exit status: 0.
A separate JSON receipt records the observed counts and four exact examples.

## 6. Current literature relevant to the method boundary

Cintioli, On the Distribution of Dense Golomb Rulers, arXiv:2612.00687v2
(revised 2026-12-02), states the sharp WT-triple coefficient 4*sqrt(2)/3 and
the barrier alpha*beta>=8/9, together with uniform positional and largest-gap
results. This is a newly checked primary-source update to the October
Carter--O'Bryant--Tao context, not a claimed solution of Erdos30.
https://arxiv.org/abs/2612.00687
https://arxiv.org/html/2610.36207v1

The next mathematical issue remains genuinely quantitative: use higher
realizability constraints, possibly the interaction of distinct carries
with the nearly covered short-difference prefix, to force a subpolynomial
surplus. The elementary identities above do not establish that step.

## 7. Polynomial-degree audit: what the identity does not add

The parent observed that, on a Boolean mark-selection vector X_z with fixed
cardinality k, the ordinal rank of a selected mark is
R_z=sum_{a<z}X_a. Thus the uncentered positional square is a cubic expression
sum_z X_z*(z-(M/k)*R_z)^2.

In fact the identity's defect term is only quadratic. Write
L_s=sum_{a<b,b-a=s}X_a*X_b. For an actual integer Sidon set, L_s is 0 or 1 and

    C_s=L_s*L_(M-s),
    H_s=(1-L_s)*(1-L_(M-s)),
    H_s-C_s=1-L_s-L_(M-s).

The degree-four product cancels in Q. On fixed-cardinality Boolean points,

    sum_z X_z*R_z = binomial(k,2),
    sum_z X_z*R_z^2 = binomial(k,2)+2*binomial(k,3)
                   = k*(k-1)*(2*k-1)/6.

The remaining weighted rank term sum_z z*X_z*R_z is quadratic. Consequently
the ordinal-variance formula reduces to a quadratic expression after these
degree-three fixed-cardinality identities. It adds no independent higher-
degree restriction to a relaxation that already enforces these reductions.
This is an exact diagnostic, not a bypass of the previously established
cubic-relaxation barrier.

The individual carry indicators and the exclusion of two carry supports
sharing a triple retain higher-degree information. A useful next step would
need quantitative control of that interaction; it is not supplied by (1).
