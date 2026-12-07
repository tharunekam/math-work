# Distinct multiples in every interval of O(n^{4/3}) consecutive integers

**Theorem.** There is an absolute C such that for every positive integer n and every integer m, the interval (m,m+ceil(C n^{4/3})] contains distinct integers x₁,...,xₙ with d dividing x_d for each 1≤d≤n.

This is an all-shifts, all-moduli bound. It removes the entire subpower factor from the stated upper estimate of Chen and Korsky, Theorem 1.1, arXiv:2607.26450v2 (August 2026). Their exponent 4/3 remains. The prize conjecture asks for n^{1+o(1)}, so this theorem is a partial result on the registered root.

We prove a local union estimate for independently translated progressions. The midpoint construction follows Chen and Korsky's parity-split incidence argument. The refinements below use actual intersections of pairs of rows to bound the number of preimages and use complementary divisors to control congruence counts after averaging both endpoints.

## 1. Local statement and notation

Let X be a positive integer, D⊆(X/2,X] a nonempty set of m distinct integer periods, and L≥4 even. For each e∈D choose S_e={a_e+je:0≤j<L}, with any integer start a_e. Assume their union U lies in a single interval of H=XL consecutive integer slots. We shall prove

    |U|≤m   implies   L³≪X.                                      (1)

In fact, for every fixed ε>0 the argument gives L³≪_ε X^ε m^(1−ε). Constants in (1) are absolute. Write σ₋₁(e)=Σ_{b|e}1/b, τ(e)=Σ_{b|e}1, and A=m^(−1)Σ_{e∈D}σ₋₁(e)≥1. Put N_X(h)=#{d∈(X/2,X]:d|h} for h>0, with N_D defined by requiring d∈D.

## 2. Multiplicity through two actual sites

For u≠w in U let r(u,w)=#{e∈D:u,w∈S_e}. Count ordered pairs of sites and ordered pairs of rows to get the two identities

    Σ_{u≠w} r(u,w) = mL(L−1),
    Σ_{u≠w} r(u,w)(r(u,w)−1)
      = Σ_{e≠f in D} |S_e∩S_f|(|S_e∩S_f|−1).

If the intersection of two rows has at least two points, they lie in one residue class modulo lcm(e,f), and lcm(e,f)≤H. Its size is at most 1+H/lcm(e,f). Thus its contribution is at most 2(H/lcm(e,f))². The same upper bound is valid for an empty or singleton intersection. Since e,f>X/2, this is at most 32(L/X)² gcd(e,f)². For fixed e,

    Σ_{f≤X} gcd(e,f)² ≤ Σ_{b|e} b² floor(X/b)
                       ≤ X e σ₋₁(e) ≤ X² σ₋₁(e).

Indeed b=gcd(e,f) is among the nonnegative terms for that pair. In particular,

    Σ_{u≠w} r(u,w)² ≤ 33 m L² A.                                (2)

This counts rows which contain *both* recovered points. Counting solely the divisors of their difference would discard the information in the row starts.

## 3. A restricted midpoint argument

Suppose |U|≤m. Write deg(z)=#{e:z∈S_e}. Fix K=256 and V={z:deg(z)≥L/K}. The sites outside V account for at most mL/K row-site incidences. The case L<2K is covered by increasing the absolute constant in (1).

In each row e consider ordered distinct positions u,w with index of the same parity. Their midpoint x=(u+w)/2 lies in S_e. There are mL(L/2−1)≥mL²/4 such triples (e,u,w). Remove triples unless u,x,w all lie in V. For a given low-site incidence, each of its three roles spoils at most L triples, since fixing that role and one endpoint determines the other. At most 3mL²/K triples are removed. Also discard triples with r(u,w)>B, where B=512A. By (2), at most (33/512)mL² triples are removed by this test: for each ordered pair (u,w) there are at most r(u,w) choices of its middle row. A fixed positive fraction of mL² triples survives.

For each surviving triple choose a second row d≠e through u. Since u∈V, this gives at least L/K−1≥L/(2K) choices. The resulting paths (d,u,e,w) number ≫mL³. Map a path to (d,x,w). The image determines u=2x−w, and each middle row in its preimage contains u and w. The fibre therefore has size at most B. For z∈V put m_d(c)=#{z∈V:z≡c mod d}. The original row containment gives w≡2x−a_d mod d. By Cauchy–Schwarz and the at-most-two-to-one map c↦2c−a_d, the number of possible (x,w) for each d is at most √2 Σ_c m_d(c)². We conclude that

    mL³ ≪ A E(V),       E(V)=Σ_{d∈D}Σ_c m_d(c)²
        = m|V| + Σ_{u,v∈V,u≠v} N_D(|v−u|).                      (3)

## 4. Complementary divisors and both endpoints

For a fixed e∈D and u∈U,

    Σ_{v∈S_e,v≠u} N_X(|v−u|)
       ≤ 8L Σ_{b|e, b|(a_e−u), b≤2L} φ(b)/b.                    (4)

To prove it, write k=|v−u|/d for each divisor d counted by N_X. Then 1≤k≤2L. With k and the sign fixed, kX/2<±(a_e+je−u)≤kX restricts j to a real interval of length kX/(2e)<k. Write g=gcd(k,e). The congruence k|a_e+je−u requires g|a_e−u and, when it is solvable, restricts j to one residue class modulo k/g. There are at most 2g possibilities per sign. Expand g=Σ_{b|g}φ(b). Each such b divides e and a_e−u and satisfies b≤k≤2L. Summing over multiples k of b proves (4), without a dependence on how large the interval start is.

For every point of V there are at least L/K original rows through it. Thus the off-diagonal term of E(V) is at most

    (K/L)² Σ_{e,f∈D} Σ_{u∈S_f} Σ_{v∈S_e,v≠u} N_X(|v−u|).

For u=a_f+jf the condition b|a_e−u holds for at most L gcd(b,f)/b+1 indices. In (4), b≤2L, so this count is ≤3L gcd(b,f)/b. Using φ(b)/b≤1 and extending the remaining divisor sum gives

    E(V) ≪ m² + Σ_{e,f∈D} B(e,f),
    B(e,f)=Σ_{b|e} gcd(b,f)/b
          ≤ σ₋₁(e) τ(gcd(e,f)).                                (5)

For the last inequality expand gcd(b,f)=Σ_{g|b,g|f}φ(g). The sum over b|e, g|b of 1/b is σ₋₁(e/g)/g. Each resulting term is ≤σ₋₁(e). This proves (5). The cutoff b≤2L before the endpoint averaging is why no short-interval sieve is needed.

## 5. Two elementary moment estimates

For each fixed positive integer t,

    Σ_{e≤X} σ₋₁(e)^t ≪_t X,     Σ_{e,f≤X} τ(gcd(e,f))^t ≪_t X². (6)

Expand the first sum as a sum over divisors a₁,...,a_t. The number of their common multiples up to X is at most X/lcm(a₁,...,a_t). Since the lcm is at least (a₁···a_t)^(1/t), the sum divided by X is at most (Σ_{a≥1}a^(−1−1/t))^t<∞. For the second bound group pairs by their actual gcd h. There are at most (X/h)² pairs for each h, and Σ_h τ(h)^t/h² converges. For an elementary proof of convergence, τ(h)^t≤d_{2^t}(h), the ordered 2^t-factor divisor function. At each prime-power level record the subset of the t chosen divisors that contains that level. The 2^t resulting factors determine the original divisors. Summing d_{2^t}(h)/h² gives ζ(2)^{2^t}.

Applying Cauchy–Schwarz to (5) over all pairs e,f≤X and using both eighth moments in (6) shows Σ_{e,f≤X}B(e,f)^4≪X². Write ρ=m/X. The second moment of σ₋₁ and Hölder's inequality for the m² pairs of D now give

    A ≪ ρ^(−1/2),        E(V) ≪ m² ρ^(−1/2).                     (7)

The diagonal m² in (5) is already within this bound. Substitution into (3) yields mL³≪m²ρ^(−1)=Xm. This proves (1). More generally one may use a fixed p-th moment for A and a fixed q-th moment for B. The resulting loss is ρ^(−1/p−2/q); taking 1/p+2/q≤ε gives the stated sparse-family version. Only fixed exponents 2 and 4 are needed for the absolute all-rows bound.

## 6. Matching every row

For each dyadic integer X=1,2,4,...,2^ceil(log₂ n), take the periods e≤n in (X/2,X]. Reserve one disjoint block of XL consecutive slots with L even, at least 2K, and L³ strictly greater than the absolute constant from (1) times X. One can choose L=O(X^(1/3)+1). Each row e≤X has at least L multiples in this block. Choose L consecutive multiples in each row. If Hall's condition failed, some nonempty D would have union of fewer than |D| points, contradicting (1). Hall's theorem supplies the desired distinct representatives inside this block for all rows in its band. The bands use disjoint blocks, and their total length is O(Σ_X X^(4/3))=O(n^(4/3)). This proves the theorem for every starting integer. The same local estimate permits completely independent residue classes for the rows, since the argument only uses divisibility of differences inside each row.

## Reproduction, scope and antecedent

`node check_actual_fibres.js` checks the two exact identities in (2), the pairwise intersection estimate, each image's true multiplicity, (4) including its short-divisor cutoff, and the pointwise majorant for B. Five specified finite configurations have 13,664 retained paths with all three sites of degree at least two. The accompanying receipt records the counts and parameters. The exact identities and inequalities are checked using integers. A few displayed ratios and sums in the receipt are floating-point diagnostics. Earlier separate checkers test 53,671 complementary-divisor point-row comparisons and 25,342 explicit midpoint paths. The computer is not required for the asymptotic proof above.

This proof has been checked independently within the research team. It is written mathematics, with no claim of peer review or a Lean verdict on the bound. The native stock check on the separate modular reduction and its disjoint-block Hall sublemma does not verify this manuscript.

[Chen and Korsky, Improved Bounds for Distinct Multiples in Intervals, Theorem 1.1 and Lemma 2.1, arXiv:2607.26450v2](https://arxiv.org/abs/2607.26450v2).
