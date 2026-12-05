# How many empty translates a small residual set forces

Write P for the product of the primes through x and F for some of those primes. Fix one forbidden site residue for each prime outside F. Let S be the remaining sites of a fixed length-H interval of offsets after applying those fixed rows. Put m=|S| and k=|F|. By CRT a choice of one residue for every prime corresponds to exactly one interval start modulo P in the zero-residue sieve: the start has residue equal to the negative of the chosen offset residue. Counts below therefore count distinct translates, with the same interval length.

## Multiplicity without assuming distinct residues

For p in F let M_p be the largest number of sites of S in any one p-residue. Suppose 1≤m≤k. For any U⊆F of size m, the number N of covering completions satisfies

    N ≥ m! (∏_{p∈F∖U} p) / ∏_{p∈U} M_p.

Indeed, biject the m labeled primes in U with the m sites of S and give each prime the residue of its assigned site. Every assignment so produced covers all sites. Each resulting residue vector on U occurs at most ∏ M_p times, because each prime has at most M_p choices of assigned site once its residue is specified. Finally every residue at every other prime in F is unrestricted. If m=0 every completion works and N=∏p. This is an exact lower bound on the number of distinct starts, conditional on the frozen residues. It requires no assumption that the original interval was already covered.

For a fixed 0<λ<1, take F to be the primes with λx<p≤x and H=⌊x^(1+ε)⌋ for fixed 0<ε<1. Then M_p≤⌈H/p⌉≪_λ x^ε and k∼(1−λ)x/log x by the prime number theorem. Whenever m≤k,

    log N ≥ ∑_{p∈F} log p − ε m log x − O_λ(k log log x)
          ≥ ((1−λ)(1−ε)−o(1)) x.

To check uniformity in m, insert log(m!)≥m log m−m and bound ∑_{p∈U}log p≤m log x. For 1≤m≤k the function m log(x/m) increases for large x and is at most k log(x/k)=O_λ(k log log x). The formula gives an exponential family of entirely empty translates; the hypothesis m≤k is a condition on the given earlier profile. The exponential lower bound remains smaller than P divided by any fixed power of x. It does not yield the deeper registered Fourier step requiring a positive fraction up to a polynomial factor.

## Exact count when no two residual sites collide

Suppose the sites of S have different residues modulo p for each p in F. This holds whenever H≤min F, and can hold for a sparse S in a longer interval. The number of covering completions then depends only on F and m. Inclusion-exclusion gives

    N = Σ_{j=0}^m (−1)^j binom(m,j) ∏_{p∈F}(p−j).

A specified j-site subset is wholly missed by exactly ∏(p−j) choices. An alternative evaluation keeps nonnegative integers throughout. Start with a_0=1 and a_i=0 for 1≤i≤m. For each new prime p update simultaneously by

    a'_j = (p−m+j) a_j + (m−j+1) a_{j−1},     a_{−1}=0.

An assignment that has hit exactly j distinct sites keeps this number in p−m+j residues; an assignment with j−1 hit sites can hit a new one in m−j+1 residues. After processing F, N=a_m. In particular an earlier covering of any window of diameter less than min F, using all the primes, forces m≤k for its frozen profile. On the scale H≤λx with F=(λx,x], such a profile admits a conditional fraction ≥exp(−O_λ(x log log x/log x)) of all tail assignments. This last assertion follows also from the bijection bound with M_p=1.

## What reassigning the same multi-site groups can achieve

Consider a partition of S into nonempty groups, each assigned to a different tail prime that can cover the entire group by one residue. If H−1 is smaller than each product pq of distinct primes in F, a group of two or more sites determines its tail prime uniquely. Indeed any two alternative primes would both divide a nonzero site separation, a positive integer at most H−1. Thus this particular allocation can be relabelled only on its singleton groups and unused primes. Freezing its multi-site rows, the multiplicity bound applies to the singleton groups and the remaining primes. Different partitions may provide additional completions.

At the near-linear scale H=x^(1+ε), ε<1, all p,q comparable to x satisfy this spacing condition. Tail-prime substitutions for a single fixed allocation therefore do not create extra choices at its multi-site groups. Proving that all potentially empty intervals have allocations with few such groups, or controlling the family of different allocations without overcounting, is a separate mathematical requirement. The results above do not assert that every earlier sieve profile has m≤k.

## Controls

The accompanying Python script independently checks these finite results by enumerating all choices of residues for every tested tail set. It evaluates both exact formulas in their scope, checks the multiplicity inequality for each eligible subset U, and checks the correspondence with the full primorial by scanning every interval start in small periods.

## Worst residue patterns and quantitative consequences

The occupancy count above has a further extremal property. If all moduli are at least the number of sites, making all sites distinct modulo every prime minimises the probability that the tail covers every site. Condition on all rows but one. With a single site left uncovered, its hit probability is invariant. With at least two sites left uncovered, an injective row has zero probability of finishing the cover. The all-injective arrangement is attainable using consecutive integer sites. The full proof, application of the Banks–Ford–Tao row estimate, empty-window multiplicities and the projection criterion for the catalog Fourier sublevel are in [UPPER_SIEVE_FIBRES.md](UPPER_SIEVE_FIBRES.md). The exact published endpoint for the short-prime-interval sibling is documented in [BHP-ENDPOINT.md](BHP-ENDPOINT.md).
