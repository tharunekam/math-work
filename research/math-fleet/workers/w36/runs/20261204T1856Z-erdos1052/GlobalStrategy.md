# Erdős 1052: uniformity audit and parity-sensitive valuation constraints

## Scope and present conclusion

The target remains exactly `Erdos1052.erdos_1052`: the set of all positive unitary perfect natural numbers is finite. This note records bounded research under the w36 root claim. It does not certify a solution, a disproof, a new descendant completion, or a publication-ready root file.

The complete 360-line root agent brief generated at 2026-12-04T18:55Z was read. Its latest supplier-network bounds concern specified branches. Its authors explicitly leave unrestricted outside donors, repeated-prime multiplicities, and the uniform binary-exponent bound unresolved. Those qualifications are essential. The brief's reported source-scale results and published Lean bundles have not been imported as assumptions.

No sound unconditional uniform bound emerged from the literature and valuation arguments inspected here. There is concrete progress in identifying which closure rule is sound and in excluding two invalid steps. `GlobalLemmas.lean` contains independent small structural lemmas rather than a replacement for the root theorem.

## Primary-source checks

Subbarao and Warren, *Unitary Perfect Numbers*, Canadian Mathematical Bulletin 9 (1966), 147–153, establish evenness, finiteness for fixed binary component, and finiteness for a fixed number of prime factors. These restricted finiteness statements do not provide a uniform bound. Primary scan: <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/741FD190AF22FFAC67645BCB29324531/S000843950005267Xa.pdf/div-class-title-unitary-perfect-numbers-div.pdf>, especially Theorems 1, 3, and 4; DOI <https://doi.org/10.4153/CMB-1966-018-4>.

S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, classifies the squarefree odd-part case as 6, 60, and 87360. The argument controls chains ending at Mersenne primes. Repeated prime recipients remove its unique-supplier property. Primary scan: <https://www.fq.math.ca/Scanned/27-4/graham.pdf>.

Maciejewski, arXiv:2605.20475v2, explicitly does not claim full finiteness. Its Proposition 1 proof uses predecessor divisibility to infer successor divisibility and transfers bounded-box exponent caps to an unrestricted assertion. Its Lemma 2 proof treats exponent increases as preserving binary charges. Neither inference is justified. These issues concern the proposed connection to arbitrary unitary perfect numbers; they do not refute every independent computation about its auxiliary sets. Primary HTML was retrieved both through web search and directly: <https://arxiv.org/html/2605.20475v2>, sections 1.1 and 3.3. The predecessor-divisibility problem has also been reported elsewhere; no originality claim is made for recognizing it.

The brief reports Hargrave's December 2026 results for restricted repeated parts, including an unconditional cube case. The linked primary `STATEMENT.md` at <https://zenodo.org/records/24734755/files/STATEMENT.md> returned HTTP 403 to direct retrieval and was unavailable through the web reader. This run therefore does not independently certify that bundle's latest statements, hypotheses, compilation, or axiom audit. No lemma is imported from it. Even the restricted classifications described by the brief would leave unbounded repeated-part complexity outside their scope.

## Exact arithmetic and the missing quantifier

For a positive even unitary perfect number write

\[
n=2^a\prod_{p\in P}p^{e_p},\qquad a\geq1,\quad e_p\geq1,
\]

where P is the finite set of odd prime divisors. The unitary divisor product formula has now been proved from the exact upstream definition in `UnitaryDivisors.lean`; for the displayed even decomposition the complete balance is

\[
(2^a+1)\prod_{p\in P}(p^{e_p}+1)
 =2^{a+1}\prod_{p\in P}p^{e_p}. \tag{1}
\]

It gives the exact binary budget

\[
a+1=\sum_{p\in P}v_2(p^{e_p}+1), \tag{2}
\]

and, for every odd prime r in the complete support,

\[
e_r=v_r(2^a+1)+\sum_{p\in P}v_r(p^{e_p}+1). \tag{3}
\]

Equation (3) has to hold at every prime, including primes newly introduced by successors. Checking selected columns is insufficient. The root's `BinaryBudget.lean` proves directly from (1) that `P.card ≤ a+1` when its finset consists of the full odd prime-power components; no valuation API is needed for that deduction. This is a bound depending on a. It cannot be read backwards as an upper bound on a.

Together with fixed-component finiteness, an unconditional bound on the number of full components would finish the root. Together with fixed-binary-component finiteness, an unconditional bound on a would finish it. Neither antecedent is proved in this run. A theorem of the form “for each fixed parameter there is a finite set” still allows an infinite union as that parameter varies.

## Why numerical exponent closure is unsound

For any odd p and every even e, including zero,

\[
v_2(p^e+1)=1. \tag{4}
\]

Indeed write e=2k and p^k=2u+1. Then

\[
p^e+1=2(2u^2+2u+1),
\]

whose second factor is odd. This is proved generally in `padicValNat_two_even_pow_add_one`.

Consequently a lower bound on e does not supply the binary valuation of the actual component. The concrete comparison

\[
v_2(7^1+1)=3>1=v_2(7^2+1)
\]

is kernel checked by `successor_binary_charge_not_monotone`. A closure process that raises a provisional exponent from 1 to 2 must allow its current binary charge to drop. Retaining the old charge can produce a false overshoot certificate.

Preserving parity alone does not preserve odd-prime divisibility: 5 divides 3²+1=10, whereas 5 does not divide 3⁴+1=82. This also has a small formal certificate. The correct monotone relation is stronger: when e'=e·t with t odd,

\[
p^e+1\mid p^{e'}+1. \tag{5}
\]

This follows from the odd-power factorization and is proved as `successor_dvd_of_odd_multiplier`. Under this relation every prime valuation of the successor is nondecreasing. A sound valuation search may branch over admissible exponent classes or use (5); it may not substitute the usual order e≤e' for that divisibility relation.

The predecessor error is independent. If p≡1 modulo q and q>2, then for every e

\[
p^e+1\equiv2\pmod q,
\]

so q cannot divide p^e+1. `not_dvd_pow_add_one_of_mod_eq_one` proves the general statement. For instance 3 divides 7−1 but does not divide 7+1. Thus a closure property for prime factors of p−1 does not follow from the successor support condition in (1).

## A concrete incomplete-balance stress case

The following arithmetic example makes the brief's warning about selected columns reproducible on small data:

\[
n=2^4\cdot17^2\cdot103^2\cdot2039=100025216624.
\]

All three odd bases are prime. The complete unitary divisor product is

\[
\sigma^*(n)=17\cdot290\cdot10610\cdot2040=106706892000.
\]

The valuations agree with 2n at 2 and at the only seed prime, 17:

\[
v_2(\sigma^*(n))=v_2(2n)=5,
\quad v_{17}(\sigma^*(n))=v_{17}(2n)=2.
\]

Nevertheless σ*(n)<2n, since 2n=200050433248. Thus the example is deficient and is not a unitary perfect number. Its abundance ratio is exactly 23076750/21631751. Trial-division primality checks and integer arithmetic were independently run in Python; this numerical example is not itself presented as a Lean theorem. It shows directly why the seed columns and the binary equation do not constitute a complete acceptance test. It does not by itself establish an infinite family or disprove finiteness.

## What a fixed repeated part actually gives

Let

\[
c=\prod_{p:e_p\geq2}p^{e_p},\qquad
n=2^a c\prod_{q\in S}q,
\]

where S is a finite set of odd primes occurring exactly once and disjoint from c. Fixing both a and c fixes the rational product required of S:

\[
\prod_{q\in S}\frac{q+1}{q}
 =\frac{2^{a+1}c}{(2^a+1)\sigma^*(c)}. \tag{6}
\]

There is at most one finite set of odd primes S with a prescribed product in (6). The argument is now formalized in `SimplePrimeUniqueness.lean`, including fixed-ratio subsingleton and finiteness corollaries. The mathematical proof is as follows. Suppose two distinct sets S,T have equal products, cancel their intersection, and choose the largest prime r in their symmetric difference. Without loss r∈S. Cross multiplication gives

\[
\prod_{q\in S}(q+1)\prod_{q\in T}q
 =\prod_{q\in T}(q+1)\prod_{q\in S}q.
\]

The right side is divisible by r. On the left, no q in T equals r, each q+1 with q<r is smaller than r because both q and r are odd primes, and r does not divide r+1. Thus r cannot divide any left factor, a contradiction.

This uniqueness is useful for enumeration and exact support reconstruction. It supplies no bound on a. Even if one proved finiteness for each fixed c while allowing a to vary, global finiteness would still require controlling the possible repeated parts c. Neither a finite search through c≤C nor classifications of finitely many shapes p²,p³,… close that quantifier gap.

## A uniform abundance estimate, and its precise limitation

One elementary estimate survives arbitrary repeated-part size. List the distinct odd repeated primes in increasing order p₁<…<pᵣ. Then pⱼ≥2j+1 and eⱼ≥2, so

\[
\frac{\sigma^*(c)}c
 =\prod_{j=1}^r(1+p_j^{-e_j})
 \leq\prod_{j=1}^r\left(1+\frac1{(2j+1)^2}\right)
 \leq\frac{4(r+1)}{3r+4}<\frac43. \tag{7}
\]

For completeness, set F(j)=4(j+1)/(3j+4), with F(0)=1. For every j≥1,

\[
\frac{F(j)}{F(j-1)}=1+\frac1{3j^2+4j}
 >1+\frac1{(2j+1)^2}.
\]

Multiplying proves (7), including r=0 separately. This proof is elementary and supplied in full; it is now encoded in `RepeatedPartAbundance.lean`, together with the simple-component consequence for a rational balance.

In particular a unitary perfect number must have at least one simple odd prime: otherwise (1+2⁻ᵃ)σ*(c)/c is strictly below (3/2)(4/3)=2. More quantitatively its simple-prime abundance must exceed (3/2)/(1+2⁻ᵃ). This is a lower bound on what the simple part must contribute. It is not an upper bound on its size or number of prime factors. Repeated exponents can grow while their own abundance factors approach 1; (4) also shows that even exponents consume only one binary unit regardless of size. The useful uniform estimate therefore does not yield the required global parameter bound.

## Consequence for further research

A prospective global argument must simultaneously control unrestricted simple-prime supply and unrestricted repeated-prime capacity. Valid finite-parameter tools are: complete valuation equations, odd-multiple successor divisibility, unique reconstruction of a simple-prime set from fixed background data, and abundance bounds with every parameter retained. A proof that concludes a global bound from a finite closure or from exponent floors alone needs an additional theorem. That additional theorem is substantive new mathematics; restating it as a residual hypothesis does not solve the root.

The useful next verification work is to connect the independently checked divisor API and component arithmetic without importing any sorry-bearing upstream theorem. It should keep the uniform bound as an explicit open obligation. All partial source evidence and general lemmas in this note are research checkpoints, not evidence that `OMA.solution` for the root has been completed.


## Checked algebraic boundary

`AlgebraicBoundary.lean` supplies a formal family of arbitrary-cardinality positive factor sets with successor-product ratio exactly two: the intervals `[m,2m)`. Therefore a uniform factor-count bound cannot follow from positivity and the product equation alone. The missing root proof must retain the prime-power and coprimality information. `UnitaryFiniteness.lean` now proves the bounded-prime-factor finiteness result and the exact equivalence between root finiteness and a uniform prime-factor-count bound, with the bound explicitly unproved.
