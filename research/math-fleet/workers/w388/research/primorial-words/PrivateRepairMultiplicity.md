# Count of fresh-prime repairs for a prescribed primorial pattern

After the old phases have been reset, let D be the finite set of desired surviving marks and E the b exposed nonmarks that still require coverage. Assume D and E are disjoint, put m=|D|+b, and use all R primes q in (u,x], where u≥αx for fixed 0<α<1. The diameter of the input interval is at most x². Choose the new class modulo each q independently and uniformly. These are precisely the labeled Chinese-remainder lifts of the retained assignment.

## A uniform finite lower bound

For a fixed e∈E and each other t∈D∪E, the nonzero difference e−t has at most two distinct prime divisors q>u as x grows: three factors exceed α³x³>x². Exclude these at most 2(m−1) label choices per e. Assign a different remaining prime to each e, one at a time. Its class must be e modulo that prime, thus covering this one exposed site and missing all other named sites. All unnamed primes are then required to avoid every member of D∪E. Such outcomes distinguish their labeled assignments because each e is hit by precisely one fresh prime. Consequently, for m<min(q) and R>2(m−1)+b−1, the probability satisfies

$$
\Pr(D\text{ survives and }E\text{ is covered})
\;\ge\;\prod_{i=0}^{b-1}\frac{R-2(m-1)-i}{x}
\prod_{u<q\le x}\left(1-\frac{m}{q}\right).
$$

Every factor in the first product pays for the probability of choosing one specified residue once the label is fixed, and counts enough distinct available labels. For the second product one may include the selected primes too because their extra factors are ≤1. When the interval diameter is smaller than min(q)², the multiplicity bound 2 can be replaced by 1. When every pair has difference smaller than min(q), it can be replaced by 0.

For a fixed fractional reserve u=⌊αx⌋ and m=o(R), the prime number theorem gives R≍x/log x and Σ_{u<q≤x}1/q≪1/log x. The conditional log probability is at least

$$
  -b(\log\log x+O_\alpha(1))-O_\alpha(m/\log x).
$$

No probabilistic model is imposed on the old optimum. Its already chosen residue vector has density 1/P(u) among the full primorial translates. Each freshly matched outcome contributes a distinct lift. At the largest ranks in SaturatedPhases.md, the mean exposed charge in Brunel's full-height model is O(x/(log x loglog x)). One may bound b by a fixed multiple of this mean on a fixed positive fraction of choices, paying an additional exponent O(x/log x) above log P(u). On a fraction 1−o(1), Markov instead costs a factor tending arbitrarily slowly to infinity. This count is an improvement in the number of lifts provided by an existing repair, without a reduction of the required old height.

## Exact probability for separated labels

Suppose all m named sites are distinct modulo every fresh prime. This is automatic when the hull has diameter <u. Write V_m=∏(1−m/q), w_q=1/(q−m), λ=Σ w_q. The probability of sparing D and covering E is obtained by summing monomials involving every variable in the polynomial

$$
 V_m\prod_q\left(1+w_q\sum_{e\in E}z_e\right).
$$

There is also an exact probability formula with positive terms. For each e draw an independent Poisson variable of mean λ conditioned to be positive. Independently label each occurrence by q with law w_q/λ. Then

$$
 \Pr(D\text{ survives and }E\text{ is covered})
 = V_m(e^\lambda-1)^b\,\Pr(\text{all occurrence labels are distinct}).
$$

Indeed, conditional on counts n_e, the Poisson weights supply ∏λ^{n_e}/(n_e!(e^λ−1)). Labeled assignments with all q distinct correspond to terms of the polynomial above, with exactly ∏n_e! orderings per assignment. For b≥1, m=o(R) and fixed α, one has max_q(w_q/λ)=O_α(1/R), λ=O_α(1/log x), and the total number N of occurrences has E[N(N−1)]≪b². The latter follows from E[n_e]=λ/(1−e^{−λ}) and E[n_e(n_e−1)]=λ²/(1−e^{−λ}). Union bounding the identical-label pairs proves a relative error O_α(b²/R) in the leading expression V_m(e^λ−1)^b. In particular that expression is a relative asymptotic when b=o(√R). The case b=0 reduces exactly to V_m.

The separation condition is substantive. Fix a fresh q₀ and put b exposed sites in one progression of difference q₀, with a bounded protected set in other classes modulo q₀. If all other fresh primes spare the protected set, selecting its single class modulo q₀ repairs the entire progression. This has probability at least (1−O(1/log x))/q₀. At b≥(1+η)log x/loglog x the corresponding separated-site probability is o(1/x), while the progression still fits in a polynomial-size old window. This example concerns the fresh repair phase only.

## Finite checks

For arbitrary finite sets, inclusion–exclusion evaluates the exact integer number of allowed class vectors as the signed sum over S⊂E of ∏_q(q−|{t mod q:t∈D∪S}|). A separate positive bitmask recurrence adjoins one new prime at a time and records the covered subset of E; it independently gives every count in the attached 16 examples. A third recurrence counts the private injections, rejecting repeat coverage and multi-hit rows, and tests the proved lower bound with integer arithmetic. At fresh cutoff 149 and b=8, the separated example has probability about 4.16057·10⁻⁹, while eight sites lying in one class mod 79 have probability about 0.00885914. Each case has three protected sites and the same fresh primes.

The attachment is a reproducible numerical check of precise finite counts. The lower-bound proof conditions on an arbitrary old assignment; the analytic conversion to an extremal-height word count additionally invokes the published survivor estimates and PNT identified in SaturatedPhases.md. The registered Θ order for Y remains open.
