# Arbitrary positive lower Banach density hosts

Let S be any set of positive integers of positive lower Banach density δ. For every h≥2, 0<γ≤2/(h²+2), and 0<c≤δG^{−1/h}, where G=(h+1)(h+2)(h²+1)h^{2h−3}, there is a B_h set A⊂S extending any prescribed finite B_h prefix in S such that

    A(X) ≫ X^γ,    liminf log A(X)/log X = γ,    limsup A(X)/X^{1/h} = c.

Furthermore its subsequential scaled counting measures on [0,1] include every measure dominated by 2^{−(1−1/h)}c times Lebesgue measure. This applies even for arbitrarily small positive δ. Prescribed finitely many forbidden sites disjoint from the prefix can be removed from S. A general such host may preclude global maximality completely: if S=Mℕ with M>h then every B_h subset of S admits adjoining 1, since equality of h-sums forces identical numbers of copies of 1 modulo M. This host class and the density-one host class are distinct: a density-one host can have arbitrarily long gaps.

## A uniform residue version

Let σ be a finite nonnegative Borel measure on Ẑ with δ₀=σ(Ẑ)>0. Assume for every positive integer m and residue r modulo m that

    liminf_{N→∞} inf_{u≥0} |S ∩ [u,u+N) ∩ (r mod m)| / N ≥ σ(r mod m).

Automatically σ≤Haar. For any 0<c≤δ₀ G^{−1/h}, put ρ=cG^{1/h}/δ₀. The same A can realize every measure dominated by

    2^{−(1−1/h)} ρ G^{−1/h} dt ⊗ σ

on [0,1]×Ẑ, while retaining the specified exact limsup and all-scale lower exponent. For S periodic one can take σ to be Haar restricted to its occupied residue classes. The first theorem requires only the m=1 lower bound and realizes the spatial profiles, independently of whether compatible nontrivial bounds have been specified on all other cylinders.

## Pairwise independent consecutive-interval samples

Use the original quadratic field encoding with full high digits and low payload c_h+b e_h. Replace only the internal component c_h of the h-th moment by the ordinary representative of

    c_h + A i + B j + C   in F_p,

using independent uniform A,B,C∈F_p. Take the usual common delay D, a multiple of L, as in [SubfieldPrescribedExponent.md](SubfieldPrescribedExponent.md); D can be deterministic for these uniform hosts. The modified digit is the least significant ordinary integer digit. At each fixed parameter (i,j) the final physical site is therefore **uniform on an interval of p consecutive integers**, regardless of the other high digits and of D. At any two distinct parameters the positions are independent, since evaluating a random affine linear function at two distinct inputs surjects uniformly onto F_p². Coincidence of the corresponding physical sites cannot occur because their distinguished i,j digits differ. The graft is still B_h: its higher moments and fresh-count marker are unchanged, and in an all-fresh equality the sums of i and j and the common number of summands recover the removed affine term in the last moment.

By uniform lower density each site survives in S with probability at least δ−o(1), uniformly in its own location. For any k fixed parameters the number surviving has variance at most k by pairwise independence. Chebyshev gives probability O_δ(1/k) of retaining fewer than δk/2 of these sites, for sufficiently large p. Apply this to the dyadic prefixes of the p subfield parameters i and to the dyadic outer prefixes of t whole j-cells with pt parameters. Require the subfield prefixes only from k of order p^{2/h} upward in the regular prime regime, or only the complete subfield in the enlarged prime regime. The sums of the failure probabilities tend to zero. Therefore at all original front heights the count is bounded below up to a constant factor exactly as required in the companion construction. Translating by D is harmless even for portions compressed into the delay because the survival estimate is uniform in physical locations. In particular all ordinary, arbitrary-γ lower-growth and bottleneck arguments of SubfieldPrescribedExponent.md persist.

For the residue version let σ_r=σ(r mod m). In a particular j-cell the expected number surviving in the given residue class is at least p(σ_r−ε) and its variance is at most p. For each fixed m the additive error ε can be made arbitrarily small uniformly in all locations and r. Choose factorial moduli m increasing sufficiently slowly with p that m=o(√p) and mε=o(1); this uses only the finitely many uniform lower inequalities at each stage. For example first impose additive tolerance m^{−2} for each given factorial. The expected deficit below pσ_r in a j-cell is at most pε+√p by the variance bound. Summing over all p cells and m classes gives o(p²) total deficit in expectation, hence an o(p²) loss with probability tending to one by Markov. This event can be imposed together with the dyadic front bounds.

Keep the full surviving first J subfield-growth cells as in the companion note. At all other cells retain up to floor(ρpσ_r) in each residue r. At the full-profile and high terminal reserve stages a total of ρδ₀p sites per cell is thus available up to rounding and an aggregate o(p²) loss. At the halfway observation, any target dominated by the displayed product has per-bin requests at most (ρ+o(1))pσ_r after normalization. The total shortfall from the availability bounds, rounding and mesh likewise vanishes after division by p². In the spatial-only version take one bin per cell with target fraction ρδ=cG^{1/h}, using the m=1 bound directly. The last occupied cells reach the required endpoint, and only a negligible number of mandatory lower-growth sites enter the measured macro profile. The arguments of [SubfieldMomentProfiles.md](SubfieldMomentProfiles.md) and [SubfieldMomentResidues.md](SubfieldMomentResidues.md) now give the exact c and the simultaneous weak universality by countable approximation. The trough D and the uniform lower-growth estimate prove the exact γ.

The method uses actual consecutive intervals for individual sites and their two-point independence. Thus no equidistribution of the host at larger scales, density-one assumption, or character-sum estimate for the host enters this transference result.
