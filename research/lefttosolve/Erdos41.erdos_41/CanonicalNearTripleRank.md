# Near-triple incidence has nearly full rank at every large scale of a canonical cubic row

Suppose there is an infinite ordinary B₃ row satisfying a finite cubic deadline. Enlarge the constant to a positive integer C and choose the lexicographically least strictly increasing nonnegative integer row a₀,a₁,… satisfying aᵢ≤C(i+1)³ and the B₃ condition. This row exists by successively minimizing each coordinate among prefixes with a viable infinite continuation. The finite prefix compatibility of the B₃ and deadline conditions gives a viable limiting row.

For each n consider n≤i<2n. Let H=H(n) tend to infinity, where H≤log n for all sufficiently large n. Form the matrix whose rows run through **actual pairs of triples** U,V of indices of this same infinite row, with repetitions allowed and with original absolute sum discrepancy between 1 and 6H. A column is an index i in the selected shell and its entry is the multiplicity of i in U minus its multiplicity in V. A row may use indices outside the shell. There are only finitely many distinct restricted integer row vectors even when the old triples can occur arbitrarily far away.

Over the rationals this matrix has rank (1−o(1))n **on every sufficiently large shell**. Over every sequence of finite characteristics p=p(n) tending to infinity the same assertion holds simultaneously. Given the cited quantitative cube sieve one may take any H tending to infinity with log H=o(sqrt(log n)/loglog n); H≤log n is a simpler instance. These are necessary conditions for a counterexample at every finite cubic budget, independent of the fixed coefficients in the analytic price estimates.

## The finite displacement argument

Let S be any finite set of m indices distinct from zero on a lexicographically least feasible row. Suppose their deadline slack is at least H, their physical values are at least H, and every gap incident to one of these sites exceeds 2H. Then changing these values independently by integers in [−H,H] preserves all inequalities and the ordering. This statement also holds for a finite lexicographically minimal row of prescribed length, using only its existing neighboring gaps.

Write d(U,V)=Σ_U a−Σ_V a and let L_{UV} be the signed multiplicity row restricted to S. Take two trials u,v in the integer grid {0,…,H}^S, extended by zero elsewhere. Suppose all rows with 0<|d|≤6H have L(u)=L(v). Both signed deformations a±(u−v) are B₃. In fact an equality of deformed triples has |d|≤6H; when d≠0 the agreement makes their perturbation difference zero, a contradiction. When d=0 the old B₃ property identifies the two index multisets. If u≠v, one sign of the deformation strictly lowers the first changed coordinate. That violates lexicographic minimality. Thus the collection of restricted near-collision forms separates every point of the integer grid.

Choose r independent rows spanning the collection. They still separate the grid. Each has positive coefficients with total at most three and negative coefficients with absolute total at most three. Each integer form on the trial grid consequently takes at most 6H+1 values. Hence

    (H+1)^m ≤ (6H+1)^r,     r ≥ m log(H+1)/log(6H+1).

Equivalently, the common rational kernel contains no nonzero integer vector of sup norm at most H supported on the slack sites. For fixed H=1 this already gives rank at least (log 2/log 7)m from defects at most six.

Every nonzero r-dimensional minor that witnesses this rank has determinant of absolute value at most (3√2)^r by Hadamard's bound on its row norms. If its reduction modulo the prime p has rank t, then p^(r−t) divides the determinant, by integer Smith normal form. Thus the full matrix has rank at least r(1−log(3√2)/log p) in characteristic p. This last refinement was suggested by the w48 parent worker.

## How many sites have the required slack?

All positive differences between distinct B₃ sites are unique by two-term cancellation. Across the entire row there are at most 2H gaps of length at most 2H. Removing both endpoints loses at most 4H sites. At large ranks the nonnegativity condition is automatic.

Every remaining site with insufficient deadline slack obeys |aᵢ−C(i+1)³|≤H. By the finite matching transfer in CubicPerturbationSieve.md, the size of this set on [n,2n) is at most O((1+H)^(1/9) n exp(−c sqrt(log n)/loglog n)). The transfer uses ordinary integer triple uniqueness: for any common sum of three cubes the possible sums of matched sites lie in an interval of length at most 6H, so the matched cubes form a B₃[floor(6H)+1] set. The quantitative bound follows from theorem 1.7 of Croot, Mao, Pohoata, Sheffer and Yip, [A combinatorial large sieve for Sidon sets, distances, and norm forms](https://arxiv.org/html/2606.17487v2#S1.T7). This gives m=n−o(n) and completes the proof. Alternatively the hereditary modular fourth-moment argument in HereditaryResidueSieve.md supplies sufficiently slow H tending to infinity via elementary congruences, with a weaker rate.

## Matched certificates for one-sided interval compression

No cap slack, asymptotics or external sieve is needed for this companion. Choose finitely many sites i>0, with integers tᵢ between 0 and aᵢ−aᵢ₋₁−1. Independently lower site i by xᵢ in [0,tᵢ]. Every trial stays increasing, nonnegative and below all deadlines. The entire grid with only the origin removed therefore has a nontrivial compressed triple collision. Its original discrepancy is nonzero with |d|≤3 maxᵢ tᵢ. Each collision defines a proper rational affine hyperplane L(x)=d avoiding zero. Restrict to those hyperplanes meeting the grid; a finite subcover exists even on an infinite row.

There are distinct such hyperplanes that can be matched to the sites, tᵢ per site, each with a nonzero coefficient on its matched site. For any subset J fix all other coordinates to zero. The positive dimensional grid on J minus its origin is covered by hyperplanes using at least one coordinate of J. At least Σ_{i∈J}tᵢ are necessary: the product of their linear equations vanishes on the punctured grid and is nonzero at zero. Reduce each degree using the monic polynomial ∏_{j=0}^{tᵢ}(Xᵢ−j). The reduced polynomial has the same evaluations, total degree has not increased, and by interpolation it is a nonzero multiple of ∏ᵢ ∏_{j=1}^{tᵢ}(Xᵢ−j). Its total degree is Σtᵢ. Hall's theorem applied to tᵢ copies of each site gives the matching. The same proof applies to shrinking actual consecutive gaps and all their later sites together. There the form's ith coefficient is the difference in upper-block counts and |d|≤3Σtᵢ. The sparse bound 3 max tᵢ belongs to independently moved sites. This polynomial step is the punctured-grid theorem of Alon and Füredi, [Covering the Cube by Affine Hyperplanes](https://web.math.princeton.edu/~nalon/PDFS/Publications/Covering%20the%20cube%20by%20affine%20hyperplanes.pdf).

Taking full capacities on the first n positive-index sites matches aₙ−a₀−n distinct certificates. The usual count of unordered triples implies cubic order in n for this number on a cubic-capped row. This makes the obstruction identities at individual cuts in ParetoGapCompression.md simultaneously distinct, allowing different witnesses to involve overlapping vertices.

## Verification scope

NearTripleDeformation.lean proves the signed form bounds, actual preservation of index-triple uniqueness under both bounded perturbations, and existence of a distinguishing near-triple relation whenever the two opposite perturbations cannot both remain B₃. Its receipt is in receipts/near-triple-deformation-kernel.json. The dimension estimates, modular rank consequence, sieve and Hall matching above are mathematical proofs. A contradiction between this high rank and unrestricted integer B₃ uniqueness is still missing.
