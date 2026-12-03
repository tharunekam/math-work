# Fixed-subset H2 top-block averaging for every q=1 component

This result settles the complete ordered coefficient comparison for every fixed subset size `s` in H2 having `q=1`. Here `qn+b=2n−2−2s` with `0≤b<n`. The exceptional all-selected branch is identified with `s=0`. The `q=0` mixture is still unresolved.

## Scalar local lemma

Take `g≥2`, integer `0≤u≤g`, and `L=g+2u`. An urn on `g` colors contains one copy of each color, plus two additional copies of each of `u` uniformly chosen distinct colors. For any designated color, let `C` be its count, so `C=1+2 Ber(u/g)`. Then for every `0≤d≤L`,

    E binom(L−C,d) ≤ binom(L,d)(1−1/g)^d.

This compares the probability that d draws from the urn without replacement avoid the designated color with the same probability for d independent uniform draws.

The cases d=0,1 are equalities. Put `p=1−1/g`, `w=d/L`, `t=u/g`. For a given C, the no-hit probability is `(L−d)_C/(L)_C≤(1−w)^C`; here the descending factorial ratio is zero when the avoidance is impossible. Averaging upper bounds it by

    (1−w)(1−t(2w−w²)).

For `0<w<1`, using `−log(1−a)≥a+a²/2`, and retaining the cubic term `w³/3` for the first logarithm, we have

    −log[(1−w)(1−t(2w−w²))]
      ≥ (1+2t)w + w²[1/2+w/3−t+t²(2−w)²/2]
      ≥ (1+2t)w + w²/3.

The quadratic bracket is bounded below by `1/2+w/3−1/(2(2−w)²)≥1/3`. The final inequality is equivalent to `(1+2w)(2−w)²−3=(1−w)(1+5w−2w²)≥0`. The endpoint `w=1` has zero avoidance probability.

The log series also gives `−log(1−1/g)≤1/g+1/[2g(g−1)]`. Since `(1+2t)w=d/g`, the bound above is at most `p^d` whenever `d≥3L²/[2g(g−1)]`. We have `L≤3g`, so `d≥27` suffices for all g≥2.

For `2≤d≤26` and `g≥42`, inclusion-exclusion truncated at order three gives

    p^d ≥ 1−d/g + binom(d,2)g^(−2)[1−(d−2)/(3g)].

The exact urn avoidance probability is

    1−d/g + binom(d,2) E(C)_2/(L)_2
           − binom(d,3) E(C)_3/(L)_3.

The cubic term can be dropped for an upper bound (or the whole term omitted when d<3). Since `E(C)_2=6u/g` and `8ug≤(g+2u)²`,

    g² E(C)_2/(L)_2 ≤ (3/4) L/(L−1)
                     ≤ (3/4)(42/41) < 4/5.

Meanwhile `1−(d−2)/(3g)≥1−24/126>4/5`. For the remaining finite `2≤g≤41`, `2≤d≤min(26,L)`, `top_q1.py` checks the displayed lemma directly using integers. This proves the lemma.

## Additional independently sampled singleton layer

Let a second independent population add one copy of each of v uniformly selected distinct colors. If T' is the number of these v slots with an allowed label other than the designated color, then

    E binom(T',k) = binom(v,k) (g−k)/g
                  ≤ binom(v,k) (1−1/g)^k.

Indeed any k designated distinct items contain the forbidden color with probability k/g; the inequality is Bernoulli's. The two allowed-slot counts are independent. Multiplying their `E(1+z)^T` generating polynomials, all coefficients nonnegative, proves the local lemma with `L=g+2u+v` and `C=1+2 Ber(u/g)+Ber(v/g)` with independent Bernoulli terms. Interpret k=g as zero avoidance; when k>v both sides vanish.

## Complete finite top-block contraction

Fix the sizes of both global subsets in the q=1 component. Suppose the largest h inputs are equal to `a+z`, preceded by an input `a`; put `g=h+1`. Replace these g inputs by their common arithmetic mean `a+(1−1/g)z`. The normalized iid left side `(Σ a_i/n)^r` is unchanged.

Condition on the subsets' memberships on all lower labels. On the top g colors, the remaining u doubled labels and v singleton labels form independent uniform subsets. The entire top group owns `L=g+2u+v` slots, with `C` on the predecessor and `L−C` on the other h. The z^d coefficient of the averaged top factor minus the old top factor is exactly

    a^(L−d) [binom(L,d)(1−1/g)^d − E binom(L−C,d)] ≥0.

The exterior factor has nonnegative coefficients, so the right polynomial can only increase coefficientwise under this top contraction. Starting at h=1, repeat with h=2,3,...,n−1. After each contraction the lower inputs remain ordered and every new gap is a nonnegative linear combination of old gaps. At the end the right polynomial equals its normalized iid counterpart at the fully equal input vector, namely the original arithmetic mean to power r. Thus the normalized fixed-s right polynomial lies below the iid polynomial coefficientwise after cumulative substitution for *every* q=1 component. No cross-s cancellation is required.
