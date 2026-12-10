# Sequential distortion with local union fibers and charged events

Generation 51, W39. Restricted progression admissibility, not the universal A154404 conjecture. This adapts the sequential distortion method for covering systems (see https://arxiv.org/abs/2211.01417 and references there) to the exact period-fiber setup of generations 47–50. The underlying distortion principle is prior art; the formulation below and the explicit Fibonacci wheel are the contributions here. No claim of improvement over every grouped or direct avoidance argument.

## Lemma

Let μ be a product probability measure on finitely many finite spaces X_1,...,X_d. Each hard event is a union of cylinder atoms; split into atoms and assign each nonempty-support atom to the largest coordinate index in its support. Constant false atoms can be discarded; a constant true hard atom is an immediate obstruction. Let B_i be the union of the atoms assigned to i. For prefix x let f_i(x)=μ_i({y:(x,y) belongs to B_i}), so f_i depends only on the union T_i of earlier supports in B_i. Choose 0<δ_i<1. Sequentially replace the conditional μ_i density by g_i:

* If f_i≤1−δ_i: density zero on the bad fiber and 1/(1−f_i) on its complement.
* Otherwise: density 1/δ_i on the complement and (f_i−1+δ_i)/(δ_i f_i) on the bad fiber.

At f_i=1 the density is one on the whole fiber. These formulas are nonnegative, normalized and bounded by 1/δ_i. Let ν be the resulting law. For any nonnegative function h depending only on coordinates S, integrate the joint density in reverse order: on coordinates not in S use normalization of g_i, and on coordinates in S bound g_i by 1/δ_i. This proves E_ν h ≤ (product_{j in S}δ_j^{-1}) E_μ h. In particular

    ν(B_i) = E_ν [(f_i−1+δ_i)_+/δ_i].

One can use the local union-fiber bound

    b_i = min(1, product_{j in T_i}δ_j^{-1} E_μ [(f_i−1+δ_i)_+/δ_i])

or refine it by writing the nonnegative exceedance function as a sum of nonnegative functions of smaller supports and bounding each separately. In particular a zero exceedance gives zero cost, regardless of the number of assigned atoms. This computes local fibers only, not the full product of all variables. It allows full fibers at certain prefixes, unlike a sufficient criterion requiring every legal prefix to have a continuation.

For a moment alternative let a=1−δ_i, r≥2. Maximizing (x−a)_+/x^r over x≥0 gives (r−1)^{r−1}/(r^r a^{r−1}), by differentiation (also valid when x≤1). Group assigned atoms with identical prefix cylinder C_G, and let c_G be the μ_i measure of their union of final-coordinate cells. Then f_i≤Σ_G c_G 1_{C_G}. Expansion of its r-th power bounds the distorted r-th moment by

    Σ_{G_1,...,G_r} (product c_G) μ(∩ C_G) product_{j in union supp(C_G)}δ_j^{-1}.

Incompatible nested prime-power cells contribute zero. Each coordinate is charged once in an intersection. Multiply this moment bound by (r−1)^{r−1}/(δ_i r^r a^{r−1}) to obtain another valid b_i; take the smaller certified bound.

For soft events E_j (one event per charged prime, not one per atom), let H count soft hits. Bound ν(H≥k) by E_ν binom(H,k)=Σ_{|I|=k}ν(∩_{j in I}E_j). For each intersection take the smaller of its probability cap 1 and any union-of-cylinders bound computed with the same marginal domination. Exact unions on small supports can be used directly; overlapping atom expansions are upper bounds only. If C is the resulting factorial-moment bound and Σ b_i+C<1, the union bound gives ν(no hard hit and H<k)≥1−Σb_i−C. Since the joint density is at most product δ_i^{-1},

    μ(no hard hit and H<k) ≥ (product δ_i)(1−Σ b_i−C)>0.

No dependency-degree restriction is needed, but the numerical certificate may fail; neither moments nor positivity are asserted for arbitrary families. Arbitrary prime-power supports and nested cells are allowed. Independent components may be certified separately and their positive lower bounds multiplied. No independence between hard events has been assumed.

## Exact wheel with unavoidable greedy dead ends

Take u≡1 mod12 and unit coordinates x_q=u mod q for q=5,7,11,13. The twenty distinct odd primes and their exact matrix periods and target residues are in result.json; verify.mjs checks the actual predicates F_{6u}≡R mod p, not merely assumed congruence cells. This reuses the verified period inventory of generation 47 (742caaf1d85a465636e320cbcbd27e14dc5f38cd), with new residue choices. The bad fibers have sizes

| coordinate | domain | hub x_5=1 | hub=2 | hub=3 | hub=4 |
|---|---:|---:|---:|---:|---:|
| 5 |4|2|2|2|2|
| 7 |6|6|5|4|4|
| 11 |10|4|5|4|4|
| 13 |12|5|6|5|5|

Use order 5,7,11,13 and δ=(1/2,1/6,1/2,1/2). Only x_5=1 at step 7 gives positive exceedance: full fiber, conditional failure 1. Its probability is at most (1/4)/(1/2)=1/2. The other steps have zero cost. With no charged events, the theorem gives original avoidance probability at least (1/48)(1−1/2)=1/96. Direct enumeration gives exactly 30 of 2880 assignments, so this particular bound is sharp. The original union bound is 6204/2880>1. Every one of the 24 variable orders has a legal prefix that cannot be extended at some step (verified independently): when 5 precedes 7, hub 1 fills the 7-fiber; when 7 precedes 5, leaf 5 together with the hub singleton constraints fills the 5-fiber. This rules out the *all-legal-prefix* greedy sufficient criterion for every ordering, not greedy search with backtracking or other avoidance theorems.

The CRT progression has M=35302507887792693251027079051787637814900404360001242, R=20065351164542521362494720515311441902374361608346611. A valid u=97 gives no odd-prime hit. Choose a positive t≡2 mod4 and t≡(p+1)/2 mod p for every listed odd p. CRT permits this. The Catalan identity C_t=binom(2t,t)/(t+1) and the carry valuation imply p divides C_t: there is a units carry in t+t modulo p, and p does not divide t+1. For p=2, v_2(C_t)=s_2(t+1)−1≥1. Thus C_t is 0 modulo every prime dividing M. F_{6u} is even and R odd; consequently gcd(R−F_{6u}−C_t,M)=1. Dirichlet gives infinitely many odd primes in that class, hence infinitely many represented n≡R mod M, with fixed registered indices s=6u≥2,t≥1. This does not show every n in the progression is represented.

## Reproduction

Run node verify.mjs. Primary uses recurrence periods, trial division, incremental CRT, local unit enumeration and global residue enumeration. Audit independently uses modular fast doubling, sieve prime tests, proper divisor period checks, explicit CRT basis and Cartesian enumeration, verifies every actual Fibonacci predicate and exact distortion mass, and exhausts all 24 variable orders. The density cap and abstract lemma are written mathematics, not Lean checked or independently analytically reviewed. The finite example is exact arithmetic only. No full-target solution or novelty claim for the general distortion method.
