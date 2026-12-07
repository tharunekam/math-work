# How many local palette failures must an individual B₃ site have?

Let A have n distinct sites in an integer interval of diameter R and let it be ordinary B₃. For pairwise coprime qⱼ≥2 choose arbitrary nonempty class sets Sⱼ of sizes sⱼ, without requiring any site to belong to all of them. Define

    Gⱼ = 1+(qⱼ/sⱼ−1)²/(qⱼ−1),    bⱼ = Gⱼ^(−1/3),    M=∏qⱼ,
    B = 24R/n³ + 2M/n²,            L = Σⱼ(1−bⱼ).

For x chosen uniformly from A, let Z(x) count the coordinates where x mod qⱼ is outside Sⱼ. For any 0<ε<1,

    Pr_A[Z≤(1−ε)L] ≤ B^(1/3) exp(−ε² L/2).                                    (1)

The local failures for a given site can be arbitrarily dependent. A different choice of moduli, class sets and translations is allowed for each input row. As a result, any cubic-rich row has almost all sites failing an unbounded number of tests whenever L→∞ and M=O(n²). The importance of heredity here is that the physical estimate must hold for sites selected after looking at any combination of local tests.

For each subset J, let A_J be the sites passing every test in J. The hereditary fourth-moment product bound in `HereditaryResidueSieve.md` gives

    |A_J|³ ∏_{j∈J}Gⱼ ≤ 24R+2M n.

The empty face obeys this too, since the principal fourth-energy coefficient has value 1. Thus |A_J|/n≤B^(1/3)∏_{j∈J}bⱼ. Expand the product of the nonnegative factors 1+uⱼ 1_{pass j} for any uⱼ≥0. Term by term,

    E_A ∏ⱼ(1+uⱼ 1_{pass j}) ≤ B^(1/3) ∏ⱼ(1+uⱼ bⱼ).

Set uⱼ=eᵗ−1 and divide by e^{tK}, where K is the number of coordinates. The left side becomes E_A e^(−t Z). The right side is at most B^(1/3) exp(−(1−e^(−t))L). Markov's inequality at t=−log(1−ε) proves (1), using ε+(1−ε)log(1−ε)≥ε²/2. Different uⱼ give the corresponding weighted Laplace-transform inequality.

An integral version replaces bⱼ by (2hⱼ+lⱼ)/(3hⱼ), with hⱼ=qⱼ[(sⱼ−1)²+qⱼ−1] and lⱼ=sⱼ²(qⱼ−1). Indeed hⱼ=lⱼ+(qⱼ−sⱼ)², and (2h+l)³−27lh²=(h−l)²(8h+l). The new bⱼ has the same first-order deficit as Gⱼ^(−1/3). With the physical estimate from `PalettePhysicalEnergy.lean`, a cubic envelope U³≥8R+6M+4n²M bounds all subrow faces after this rational linearization. This gives the same asymptotic consequence for M≤O(n). The attached Lean modules separate the rational polynomial estimate from the probabilistic real-exponential calculation.

## Near-cube residues on a single actual site

Take all primes 1 mod 3 through y=c log n for fixed 0<c<1. Modulo p, use any affine image with nonzero slope of the cubic residues. Constants of the affine transformations may vary arbitrarily between distinct primes and between input rows. The image has (p+2)/3 classes, so Gₚ=1+4(p−1)/(p+2)² and 1−Gₚ^(−1/3)=4/(3p)+O(p⁻²). The arithmetic progression Mertens sum and the prime number theorem give

    L=(2/3)log log y+O(1)=(2/3)log log log n+O(1),       M≤n

for sufficiently large n. Consequently, on every n-site B₃ row of diameter ≤Dn³, for each fixed η>0 the proportion of sites avoiding at most (2/3−η)log log log n of these prescribed affine cubic residue sets tends to zero, uniformly across all affine choices. Equivalently, every subset of positive relative size contains many individual sites that simultaneously fall outside that many distinct affine cube palettes. The exceptional proportion obeys O_{D,η}((log log n)^(−c_η)) for some c_η>0. The result remains true for an arbitrary B₃ row intersected with a cubic-sized physical window and compared to its own local density.

In particular, if an ambient host H has the property that every x∈H∩[1,N] fails at most (2/3−η)log log log N of these allowed local cube conditions through c′log N, for arbitrarily large N, then its B₃ subrows have zero original liminf. For all sufficiently large N this gives zero original upper normalized density as well. On a hypothetical rich subsequence n≥c₀ N^(1/3), choose c so small that c log n≤c′log N and use log log log n=log log log N+o(1). This allows each site to have its own growing list of exceptional primes.

The independent prime progression input is discussed in `HereditaryResidueSieve.md`. A general B₃ row can distribute itself over all local palettes. The theorem describes a necessary typical-site failure count for all cubic budgets.
