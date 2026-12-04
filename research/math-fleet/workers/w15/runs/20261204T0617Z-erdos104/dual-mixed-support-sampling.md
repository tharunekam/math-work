# Dualizing the mixed-support estimate

Write `R(A)` for the number of unit circles through at least three members of
the finite planar set A. The estimate in `mixed-support-spread-review.md` is

\[
R(A)\le K k^{9/7}|A|^{12/7}
\]

when k lines or unit circles cover A and `1≤k≤|A|`. Here K is absolute. If an
offered cover is larger than |A|, select one support for each covered point.
The following deductions use that estimate as stated in the preceding ordinary
mathematics note.

## Counting original points in the dual plane

Let P have n points and C have m distinct centers of P-rich unit circles. For a
quadratically dense family, `m≥εn²` and the pair cap gives `m≤n(n−1)/3`. Thus the
dual point count is `m=Θ_ε(n²)`. Each `p∈P` supplies one dual support circle
`S_p={c:dist(c,p)=1}`. All of C is covered by these n supports. If each p has
linear C-degree, all n of the support circles are themselves at least
three-rich on C once n is large enough.

Using the whole cover gives `R(C)≤K n^(9/7)m^(12/7)=O(n^(33/7))`. The guaranteed
dual lower bound from the original points is n. Even the elementary dual pair
cap is `O(m²)=O(n⁴)`, smaller than the displayed mixed upper bound at these
parameters. The witnessed density `n/m²` has order `n⁻³`. Inserting this density
in the dispersion cutoff `k≲(n/m²)^(7/9)m^(2/9)` yields `O(n^(−17/9))`, eventually
less than one. Additional dual circles, if present, could change the density.
The primal hypotheses here only certify these n distinct target circles.

## Sampling k point-centered support circles

Consider the bounded-richness minimum-degree core from the existing reduction.
Write `3≤r_c≤s` for the number of P-contacts of each center, with s fixed, and
`deg_C(p)≥ηn` for all `p∈P`, with η fixed and positive. Two distinct original
points have at most two common centers. The original star cap gives
`deg_C(p)≤n−1`. This is a relevant regime for the unrestricted question:
double-counting ordered contact pairs bounds the number of centers with at
least s contacts by `2n(n−1)/(s(s−1))`.

Choose a uniform k-subset `S⊆P`, and retain `A_S=C∩⋃_{q∈S}S_q`. For **every**
choice of S, counting incidences between S and C gives

\[
\eta kn/s\ \le\ |A_S|\ \le\ k(n-1).
\]

The lower bound divides the sum of the k point degrees by the maximum center
degree s. In particular `|A_S|=Θ_{η,s}(kn)`, including in expectation. More
explicitly,

\[
\mathbb E |A_S|=\sum_{c\in C}
 \left(1-\frac{\binom{n-r_c}{k}}{\binom nk}\right).
\]

For a fixed original point p, assign to every incident c one other P-contact
q of c. A given q can be assigned at most twice, by pair multiplicity. Retain
one center for each distinct assigned q. This gives at least `ηn/2` different
q's and equally many different centers. Partition these q's into three blocks,
each of size at least `ηn/12` for `n≥12/η`, discarding any remainder. The chance
that uniform sampling without replacement misses a given block is at most
`exp(−ηk/12)`. Hitting all three gives p three distinct A_S-witnesses. Therefore
for `T(A)=#{p∈P:|A∩S_p|≥3}`,

\[
\mathbb E T(A_S)\ \ge\ n(1-3e^{-\eta k/12}).
\]

A sufficiently large constant k depending on η witnesses at least n/2 original
points in expectation. The support estimate at these parameters is
`O(k³ n^(12/7))`, since `k^(9/7)(kn)^(12/7)=k³ n^(12/7)`. For constant k this is
still superlinear, while `T(A_S)≤n`. Increasing k can recover all of the original
points, but cannot give more than n original target circles.

## Why stricter sampling does not fix this comparison

For **every** center subset `A⊆C`, double-counting its incidences with the
original points gives

\[
3T(A)\ \le\sum_{c\in A}r_c\ \le s|A|.
\]

This applies to random thinning, selecting only centers on at least two sampled
supports, and arbitrary data-dependent choices of A. In particular centers on
at least two selected supports number at most `2 binom(k,2)`, but counting
original targets on that smaller set remains at most linear in its cardinality.
For growing |A| and fixed s, the mixed-support upper bound divided by this
linear ceiling is at least `(3K/s)|A|^(5/7)`, even with a single support.
Bounded-size A instead yields only boundedly many original target circles.

The calculation rules out a contradiction based solely on comparing `T(A)`
with this absolute upper bound for `R(A)` in the bounded-richness core. It does
not bound the extra dual unit circles centered outside P or the joint incidence
patterns linking different samples. Either of those would require additional
geometric information beyond the original-point witness count.
