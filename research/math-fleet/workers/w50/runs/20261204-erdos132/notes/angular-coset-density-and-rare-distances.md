# Rare distances from a partial angular coset on any circle

Let A be a finite planar set, let N be its size, and write R for the number of its positive distances attained by at most N unordered pairs. Normalize a circle to the unit circle by a similarity. Let Γ be a subgroup of the unit complex numbers, rotate the plane so a selected angular coset becomes Γ, take B=A∩Γ, and set h=|B|≥1 and k=N−h. Using the full intersection excludes additional sites in the same coset. A prescribed finite subset of the coset with h₀ sites gives h≥h₀. Let q=max(1,ceil(k/h)).

If Γ consists of roots of unity, no restriction on their orders or on the density of B inside a regular polygon is needed. The following explicit bound holds:

    floor(h/2) ≤ R + 44 binom(6q,2) + 6q.

In particular a positive proportion of sites in any one torsion-angle coset gives R ≥ h/2−O_C(1) for k≤Ch. The same leading term applies for k=o(h^(3/2)). This statement also holds for any subgroup Γ of finite multiplicative rank r, with 44 replaced by a constant L_r below. Rank-one examples include arbitrary subsets of the powers of a rotation through an irrational multiple of π.

## Two angular spectra

A rotation coset on a circle has the form rαΓ with r>0 and |α|=1. The squared lengths between two such cosets are values of r²+s²−rs(βX+β̄X⁻¹), X∈Γ, for some |β|=1. For the spokes from a single noncentral site at radius r into B, use s=1 and restrict X to the finite set of core directions. For the old chord spectrum of B use r=s=1. Comparing two such lists gives a Laurent polynomial

    F(X,Y)=D+b(αX+ᾱX⁻¹)−c(βY+β̄Y⁻¹),

where b,c>0, D is real and |α|=|β|=1. When D≠0 or b≠c, at most L pairs (X,Y)∈Γ² satisfy the equation. If both lists are spokes from sites of the same radius, equality of cosines gives either equality or complex conjugacy of the scaled directions. Thus lists from different orbits under rotations by Γ and complex conjugation are disjoint. The same conclusion holds for old chords versus an outsider on the unit circle: equality would put it in Γ.

For torsion Γ take L=44. Beukers–Smyth, §4.1, treats arbitrary complex Laurent polynomials and bounds the number of torsion points by 22 times the Euclidean area of the Newton polygon, unless the polynomial has a torsion-binomial factor. This polygon has vertices (±1,0),(0,±1), hence area two. A torsion-binomial component admits a parametrization X=ξz^j, Y=ηz^(−i), with ξ,η roots of unity and (i,j) primitive and nonzero. One zero index leaves uncancelled variable powers. Unequal absolute indices leave a highest power unmatched. Equal absolute indices require D=0 by constant coefficients, and matching a highest coefficient in absolute value then requires b=c. This rules out the exceptional component in all applications with unequal parameters. Each incidence into a fixed spoke grid uses a different source direction X, so 44 bounds both the number of identical values and the number of actual choices of that endpoint. For comparing two full cosets we use the bound only on distinct length values. [Beukers–Smyth, *Cyclotomic points on curves*, §4.1](https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf)

## Charging frequent distances

Group the noncentral points of A outside B by their orbits under rotations by Γ and complex conjugation about the origin. Each orbit lies on one circle and is a union of at most two rotation cosets. Include points on the original unit circle in this grouping. The center, if present, has only the value 1 for its squared spokes into B.

Call an occupied orbit small when it contains at most h/2 sites of A. If at least q small orbits occur, select one representative from each. Take the actual old positive chord spectrum from B and the q actual spoke spectra of the representatives into B. The old spectrum has at least ceil((h−1)/2)=floor(h/2) values by pinning a core site. Each new spectrum has at least ceil(h/2) since no circle centered at a noncentral representative meets the unit circle in more than two sites. Any two of the q+1 spectra meet in at most L values by the preceding calculation. Keep the old spectrum first, then remove any earlier values from later spectra. At most L binom(q+1,2) values are lost. Exclude the one center radius if necessary.

An old retained value has at most h edges entirely inside B, so if frequent it requires at least k+1 further edges. The total number of B-to-outsider incidences at retained old values is at most kL: each noncentral outsider has at most L such spokes; the possible center value has been excluded. For a retained new value assigned to the i-th orbit, there are no B-to-B edges and at most 2k_i edges joining B to that same orbit, where k_i≤h/2. A frequent value therefore requires at least h+k+1−2k_i≥k+1 remaining incidences. For each other noncentral outsider, at most L spokes into B have a value from this i-th palette. Again the center contributes none. The retained families are pairwise disjoint, so over all the charges we use each outsider-to-outsider edge at most once. Hence among all retained labels at most

    ((q+1)kL + binom(k,2))/(k+1)

are frequent. This gives R≥(q+1)floor(h/2)−L binom(q+1,2)−1−(q+1)L−k/2. The inequality k≤qh gives k/2−q floor(h/2)≤q/2, sufficient for the stated constant.

If fewer than q small orbits occur, there are at most 2q large ones because each contains more than h/2 points. The noncentral part of A therefore lies in at most M≤1+2((q−1)+2q)=6q−1 rotation cosets, including the old coset. Consider any two of these cosets, allowing them to be equal. If at least one radius differs from one, their difference spectrum has at most L values in the old full chord spectrum: coinciding cosine coefficients would require r²+s²=2 and rs=1, hence r=s=1. Exclude these values for the at most binom(M+1,2) unordered pairs of cosets. Also exclude the at most M distinct distances from the center if the center is present. All remaining old values occur exclusively among the sites on the unit circle; each has at most two neighbors at each such site, hence at most N unordered occurrences. They remain realized inside B. This gives floor(h/2)≤R+L binom(6q,2)+6q. The small-orbit loss is less than the same expression for q≥1 and L≥1.

## Finite-rank replacement for the torsion theorem

Suppose Γ has multiplicative rank r. Write E(n,s)=exp((6n)^(3n)(s+1)). Evertse–Schlickewei–Schmidt's uniform unit-equation theorem bounds nondegenerate solutions of a linear equation in n multiplicative variables on a subgroup of rank s by E(n,s). The following explicit replacement is sufficient:

    L_r = max(E(4,2r)+16, 2E(3,2r)+4).

If D≠0 divide by −D and use the rank-at-most-2r image of Γ² under (X,Y)↦(X,X⁻¹,Y,Y⁻¹), which is injective. Among degenerate solutions, cancellation of the two X terms fixes X² (at most two choices) and leaves a quadratic in Y (at most two); the Y pair gives another four. If a mixed pair cancels, its conjugate pair cancels too, impossible because D≠0. A vanishing triple fixes the remaining single term and hence one coordinate, leaving at most two choices for the other. There are four choices of remaining term. Nonempty proper vanishing subsums of one term do not exist.

If D=0, the unequal-parameter condition gives b≠c. Normalize the four-term homogeneous sum by the Y⁻¹ term. The remaining three variables can be taken to be XY, X⁻¹Y and Y², in a group of rank at most 2r. The map has kernel of order at most two. A degenerate normalized solution pairs the four original terms into two cancelling pairs. Mixed pairs are excluded because b≠c and all variables have modulus one. The remaining possibility fixes both X² and Y² and gives at most four pairs. This establishes the uniform overlap used above for arbitrary coefficient phases. [Evertse–Schlickewei–Schmidt, *Linear equations in variables which lie in a multiplicative group*, Annals of Mathematics 155 (2002), Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

The ordinary finite-radius incidence estimate is elementary. The constants 44 and L_r here invoke the cited published theorems. No Lean proof of those external inputs is claimed. The regular-polygon cosine comparison and Beukers–Smyth route originated in the parallel W50 work; the small-orbit packing and bounded-coset alternative extend it to partial cosets.
