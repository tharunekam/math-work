# Price of a nearly full prime moment-curve graft

Let p>3 be prime, let γ(x)=(x,x²,x³) over F_p, and write Γ for its image. Suppose B⊂Γ is a donor and U⊂F_p³ is the label set of an old integer B₃ row F. Consider the same-count modular gluing condition

    ((U−U)∖{0}) ∩ (2B−2B) = ∅.                       (1)

This condition detects the potential comparison of two donor sites plus one old site against another such triple. It can be imposed together with separate fresh-count tags. A true integer B₃ graft may have modular records with different integer lifts. The theorem below requires (1).

Fix C≥2. The physical encoding for each of the old and donor populations has the form t+ℓ(z₀+bz₁+b²z₂), with an integer translation t, 1≤ℓ≤C, 3Cp<b≤C' p (C' fixed), and each scalar integer digit restricted to an interval of length Cp. Reducing the three digits modulo p and applying a fixed invertible affine change of coordinates gives the field label. Each population may use its own encoding. Old sites may share a field label. The theorem uses just the stated integer encoding and (1), so applies as well when the two encoding maps are the same and actual triple equalities reduce to the common modular comparison. Each b, C and C' is bounded as specified independently of p. Use one-indexed ranks a₁<a₂<⋯ of the nonnegative union.

**Theorem.** For fixed ε>0 and p sufficiently large in terms of ε, if |B|≥(7/8+ε)p and (1) holds, then either U is contained in a translate of the vertical line L={(0,0,z)}, or U is contained in a translate of Γ or −Γ. In the latter case the chart parameters for U and B can have at most one point in common. If the integer donor contains at least one site for each member of B, then

    max_i a_i/i³ ≥ c(C,C') p^(4/3).

For the translated-curve alternative alone the lower bound is c(C,C')p². The power 4/3 is sharp for full prime-field donors under (1), even when the resulting union must be an ordinary integer B₃ set.

### Spectrum after deletion

For any nonvertical shift d outside Γ−Γ, the number of representations as a difference of two unordered γ-pair sums is at least (p−2−3√p)/4 by [the full finite-field calculation](MomentCurveShiftSpectrum.md). The two pairs cannot share a point, since cancellation would make d a site difference. Fix a point x in the upper pair. Equality between two representations with that x compares an upper singleton and a lower pair to a second upper singleton and lower pair. In a B₃ set equality of the corresponding triples makes the two records identical: in the multiset equality the upper singleton of the first comparison cannot equal either of its own lower points, hence it equals the other upper singleton. The two lower pairs then agree. The same statement holds for a fixed lower site. Repeats within one pair do not affect the argument. Thus deleting a vertex kills at most two records for this d. Fewer than (1/8−ε)p deletions, or that many with equality, leave a record once p is sufficiently large. All possible nonzero differences of U therefore belong to L or to Γ−Γ.

The projection π to the first two moments takes each nonzero native gap γ(x)−γ(y) to a unique oriented parabola gap. Indeed x−y and x²−y² recover x+y and then x,y. If U meets two distinct π-fibres, two points in one fibre have identical projected differences to any fixed point of the other. Those differences must be native, hence identical; both original points coincide. All fibres now have size at most one, and every nonzero difference is native.

Fix u₀∈U. Each u−u₀≠0 corresponds to an oriented edge (x,y) on the parameters, denoting γ(x)−γ(y). If the difference of two distinct native edges is native, their heads coincide or their tails coincide. Indeed write e₁−e₂=e₃, where eᵢ=γ(xᵢ)−γ(yᵢ). B₃ gives equality of the parameter multisets {x₁,y₂,y₃} and {y₁,x₂,x₃}. If x₁≠x₂, then x₁=x₃ and cancellation leaves {y₂,y₃}={y₁,x₂}; as y₂≠x₂ this forces y₂=y₁. A pairwise adjacent family in this rook graph has either one common head or one common tail: two distinct members agreeing in one coordinate force every third member to agree there too. Including the origin edge u₀ gives the claimed translated curve. Two old parameters belonging to B would produce a forbidden native gap under (1), since B−B⊂2B−2B for nonempty B (the set is symmetric). This proves the classification.

### Integer rank price

In the line case write m=|F|. Each unordered old triple gives a distinct ordinary integer sum. Its field label sum lies in a fixed affine line of p vectors. For each vector the sum of each original digit is fixed modulo p and in an interval of width 3Cp. Thus the number of integer sums for this vector is at most (3C+2)³. It follows that m³≤6(3C+2)³p.

For a translate of either signed curve, the highest field digit is a nonconstant polynomial of degree at most three in its parameter: the corresponding nonzero linear functional on (x,x²,x³) has at least one nonzero coefficient. An integer interval of length H permits O_C(1+H/p²) different top integer digits, since the range of the lower two terms is ≤Cp(1+b). For each such digit there are at most three parameters and at most (C+2)³ actual integer sites per parameter. This gives an interval occupancy bound K(1+H/p²), with fixed K, for the curve alternative and for the fresh curve in every case. In the two-curve case use twice that estimate on [0,a_i], choosing a fixed integer i>4K. In the line case use the fresh estimate and i=2(m+⌈K⌉+1), which is available for p large because the fresh row contains at least (7/8)p distinct labels. Then a_i≥c p²(m+1), hence a_i/i³≥c'p²/(m+1)²≥c''p^(4/3). Arbitrary relative physical translations and interleaved old and fresh sites are allowed.

### Sharp construction in ordinary integers

Take a prime s of size comparable to p^(1/3), with s³≤p, and an s-point integer B₃ row F₀⊂[0,p). For a direct construction use discrete logs to a primitive element θ of F_(s³) of the s elements θ+a (a∈F_s), in [0,s³−2]. Equality modulo s³−1 of logarithmic triple sums gives two monic cubics with equal values at θ. Their difference has degree at most two and θ has degree three, so their factors agree with multiplicity. The existence of s in a constant proportion interval follows from Bertrand's postulate.

With b=20p put g(x)=b²x+b[x²]_p+[x³]_p for integers 0≤x<p, using least nonnegative residues. Take the complete union 4F₀ ∪ {4g(x)+1:0≤x<p}. Its old labels lie on L; first and second power-sum recovery makes (2Γ−2Γ)∩L={0}, so (1) holds. Residues modulo four separate the number of fresh sites in each triple. With two fresh sites on each side, recovery of the first two power sums gives the same unordered fresh pair. With one fresh site on each side the first coordinate recovers it and the old Sidon property finishes. Three fresh sites use Newton's identities in three coordinates; three old sites use F₀. Digit sums are carry-free because b=20p. This works with repeated sites.

Up through rank m=|F₀| every order statistic is ≤4p. At rank m+j, 1≤j≤p, the m old sites and the first j new sites are all ≤C p²j. Hence the all-prefix price is ≤C(p+p²/m²)=O(p^(4/3)). This proves sharpness in exponent for a single near-full prime donor.

### Random thinning

There is a more dilute version of the classification and lower bound. At fixed nonnative, nonvertical d, there are Ω(p) witnesses above. Greedily choose Ω(p) site-disjoint witnesses, since each has at most four sites and each site meets at most two records. Independent retention probability α gives probability at most exp(−cα⁴p) that all these witnesses fail. A union bound over p³ shifts works whenever α⁴p/log p→∞. With probability tending to one the same classification holds for every old U satisfying (1). Also |B|≫p^(1/3) with high probability by binomial concentration, giving the same physical lower bound. More generally, retain independently predetermined blocks of ≤v vertices, all sites of a block together with probability α. A greedy selection gives Ω(p/v) witnesses supported on disjoint collections of blocks. If α⁴p/(v log p)→∞ the same conclusions follow (for size concentration use Var(|B|)≤vαp). The logarithmic threshold here is sufficient; no threshold optimality is asserted.

All these estimates concern a particular finite modular gluing certificate. The exact old/fresh mixed constraints across arbitrary integer scales in Erdős 41 remain open.

[Native finite audit](verify_near_full_moment_graft.py) · [Results](receipts/near-full-moment-graft.json)

The price elimination after the field counting and occupancy steps is [kernel-verified over natural numbers](finite-packing/MomentGraftPrice.lean) with [three axiom audits](receipts/moment-graft-price-kernel.json).
