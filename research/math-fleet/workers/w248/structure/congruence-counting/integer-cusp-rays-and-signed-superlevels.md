# Signed terminal descent on unbounded families of arithmetic cusp tubes

Let G=SL₂(ℤ/n) have the original four marked letters, Q=G/{±I}, Γ=PSL₂(ℤ), and α=((3+√13)/2)^(1/4). A tube consists of chosen phase centers H T^k in Q together with their right balls of radius r. All n phases and all the physical matrices in a phase ball are eligible. Multiple balls in a single cusp may intersect arbitrarily. Our new result allows arbitrarily many *different cusps* as well.

Use I for the cusp at infinity and H_j=T^j S for every integer cusp j. One may additionally use the reciprocal cusps S H_j, with |j|≥3. Each assigned point is within right distance r of a center of its cusp. The projections of opposite signed points must receive the same assignment. All unpaired physical terminals, if present, are assigned to infinity. The two rows of x give direct candidate tests: for H_j the row is j·bottom(x)−top(x); for S H_j it is the bottom row of (S H_j)⁻¹x. It must be within primitive row distance r of (0,1), up to global sign. A representative short word for this row recovers its phase by a determinant calculation.

For every used target cusp in the following list, keep the phases arriving there from the indicated source. The arithmetic hypothesis is that the radius-(r+1) balls about these centers for **distinct target cusps** are disjoint in Q. No disjointness inside one cusp is required. Also require n>α^(2r+3)+1 and signed diameter D≥6. Both an exact low-dimensional test and a uniform large family of admissible phases are given below.

* Keep right moves at every occupied cusp.
* Left S sends infinity to zero; left T and T⁻¹ send zero to +1 and −1.
* For a positive or negative integer cusp j, continue by T^sign(j) from j to j+sign(j).
* For |j|≥2, left S also sends j to its own reciprocal −1/j. If that reciprocal is occupied (allowed for |j|≥3), left T and T⁻¹ send it to 1−1/j and −1−1/j.

These are actual single physical moves. Every left move in the list sends the chosen section to its indicated target section without a phase shift. For the two last target families use the sections T^(±1) S H_j. All the indicated slopes are distinct except for deliberately reused targets. In particular the fractional parts of −1/j for |j|≥3 are distinct modulo one.

Let X be the covered part of the original terminal, m its size and s its number of singly occupied central pairs. These estimates bound the original closed bilateral neighborhood N[X].

| Occupied directions | Guaranteed physical count |
| --- | --- |
| Infinity, 0 and ±1 | 436·#N[X] ≥ 891m−199s |
| Infinity and **arbitrary integer slopes** | 1820·#N[X] ≥ 3697m−853s |
| Infinity, arbitrary integer slopes and **arbitrary reciprocal slopes −1/j, |j|≥3** | 40·#N[X] ≥ 81m−19s |

There is no bound on the number of directions, chosen phases per direction, or selected matrices per phase. In particular, when coverage is complete the actual last two signed ranks satisfy g_(D−1)≥g_D. If all terminal points are paired, the two unbounded cases strengthen this to 1820g_(D−1)≥1877g_D and 40g_(D−1)≥41g_D respectively. These are unconditional implications for the original Cayley groups whenever the stated arithmetic coverage holds. The full all-radii question remains open.

## The signed population in each target

The closed right neighborhoods in a single tube lift to ⟨Tⁿ⟩\Γ: a word of length ≤2r+2 reducing to a translation has integral lower-left entry zero since its norm is at most α^(2r+3)<n−1. Take many adjacent lifts across the cyclic cover, apply the integral right-neighborhood bound, and divide by the number of periods as in two-row-cusp-terminal.md. A completely paired selection on a true projective sphere has right expansion λ=7/4. Each lift has a two-step descending right path ending at distance at least two from every selected lift. An arbitrary selection has right expansion 3/2. Both estimates apply to each entire tube at once.

Write a for the mass at infinity. Its paired right neighborhood has size at least λ(a−s). There are s further distinct inward translation neighbors outside this paired neighborhood. Indeed, each singleton is a delayed negative translation −T^k whose centered exponent has size D−1 or D−2 and whose positive projective depth is exactly |k|_n. Take one step toward zero on the shortest translating path. The resulting projective depth is at most D−2, whereas the paired neighborhood has projective depth at least D−1. The resulting physical points are distinct: the inward map is injective on these two positive and two negative exponent magnitudes when D≥6. If an exponent is its own antipode choose one of its two directions. Thus the infinity region supplies at least λ(a−s)+s. Left S,S⁻¹ send these a signed points to a+s distinct signed targets at zero. For the numerical verifier there is another lower bound at infinity: the u singleton points of depth D−2, and their u inward neighbors of depth D−3, also give 2u distinct extras.

Let b denote the mass at zero and p and q those at +1 and −1. The zero target supplies max(λb,a+s); each first integer target supplies max(λp,b) or max(λq,b). At |j|≥2 let z be the integer mass, y the reciprocal mass (zero at |j|=2), and w the mass at the preceding integer on that half-line. The integer target supplies max(λz,w), its reciprocal target supplies max(λy,z), and the two outward translates of the reciprocal give 2y more. All these counts add by the separation hypothesis. A final empty integer target still receives the previous mass w.

## Uniform certificates for rays of any length

For integer cusps alone, split the two bounds in the zero target with right share 327/455, and in each ±1 target with right share 279/455. In every integer target farther out take right share 19/455. Each such integer also has a private reciprocal target of size at least z. In units of 1/1820 the coefficients of a,b,p,q, and of *every* farther integer mass, are 3697. The incoming coefficient from the next integer is 1744 even at the last occupied position. The total singleton loss in these units is 853. This proves the middle row of the table. With no occupied integers beyond ±1 the last target receives p and q at full weight. Taking right shares 77/109 at zero and 65/109 at ±1 gives the sharper first row.

When reciprocal cusps are occupied, use the following right shares: 29/40 at zero, 31/50 at ±1, 3/56 at all farther integer targets, and 1/70 at each reciprocal target. A mass at infinity then has coefficient 81/40. The coefficient at zero is (7/4)(29/40)+2(19/50), and those at ±1 are (7/4)(31/50)+53/56. At a farther integer the coefficient is (7/4)(3/56)+53/56+69/70. At its reciprocal the coefficient is (7/4)(1/70)+2=81/40. Each is at least 81/40, and the total singleton loss is 19/40. This proves the last row for arbitrary finite rays. Empty, unequal-length and noncontiguous sides are included by filling vacant positions with zero.

There are at most four singly occupied signed endpoints at any odd level, by the sparse translation-delay formula. For complete coverage the integer-ray estimate excludes #N≤2m−1 whenever m≥28; the reciprocal-ray estimate does so whenever m≥37. The verified all-level small-terminal theorem through 42 includes the remaining sizes. Even levels have the established parity descent. Finally every point in the closed neighborhood of any *actual terminal* belongs to one of the two last signed layers, giving the claimed comparison for the original problem.

## Exact separation without searching a cubic group

Take distinct target sections F,H. Write F⁻¹H=(a,b;c,d), so c is the nonzero determinant of their primitive first columns. Two chosen right balls centered at FT^k and HT^l meet exactly when the residue

    (a−ck, (a−ck)l+b−kd; c, d+cl)

has a projective integral lift of length ≤L=2r+2. Suppose n>α^(L+1)+|c|. Its lower left entry, after choosing its global sign, must be exactly c. If W=(A,B;c,D₀) is such an integral lift then |A|,|D₀|≤|c|L. To see this, view W acting on the upper half-plane. A right S fixes i, and a right T or T⁻¹ moves the current orbit point in real part by at most one: for an integral prefix with bottom (u,v), the absolute displacement is at most 1/(|ui+v|·|u(i±1)+v|)≤1. Also Re(Wi) differs from A/c by |D₀|/(|c|(c²+D₀²))≤1/(2c²). Integrality gives |A|≤|c|L, and applying the same argument to W⁻¹ gives the other bound.

It therefore suffices to enumerate the possible A,D₀ in those two short intervals with the prescribed residues, set B=(AD₀−1)/c if integral, and check its residue. For each surviving candidate the exact row-distance and parity formula of exact-primitive-row-word-metric.md determines whether the length is ≤L. The checker implements this test over every modulus, including when c shares factors with n. Comparisons with empty target charts can simply be omitted.

There is a useful uniform version. If all source indices satisfy |j|≤K, there are O(K+1) fixed target sections and every pair has |c|=O((K+1)²). At a given target avoid phases k satisfying |a−ck|_n≤|c|L for any competing section. For one competitor the number excluded is at most 2|c|L+gcd(n,c): each soluble residue has gcd(n,c) preimages. Thus at most O((K+1)³(r+1)) phases per source need be discarded, even after enforcing the condition at all its finitely many assigned outgoing sections. For r≤(1/(2log α)−ε)log n and K=o((n/(r+1))^(1/3)) the hypotheses hold for all sufficiently large n and a proportion 1−o(1) of phases at **each** source is available. Any choices among the remaining phases, and arbitrary subsets of their balls on the indicated sphere, share the same certificate. This is a phase density statement; no distribution assumption about actual terminal points is used.

## Consecutive descent for whole upper tails, at any radius j≥6

The same reciprocal-cusp cover suffices for every full signed superlevel Y={g:d(g)≥j}, with the same unbounded widths and phases. Let m=|Y|, t=|{d>j}|, and s the number of unpaired signed points in Y. Then

    40(g_(j−1)−g_j) ≥ m+20t−19s.

In particular g_(j−1)≥g_j at **every** j≥6 whose upper tail admits this cover. The deeper points may be anywhere in the covered tubes. No cardinality cutoff is placed on the superlevel.

Here is the additional isoperimetric input. For a finite set X in the integral modular Cayley graph, let E be any subset of its points which admit a two-step path to a vertex at distance two from all of X. Then

    4·#N_right[X] ≥ 5·#X + 2·#E.

The preceding sphere-only theorem is the case E=X. This weighted inequality covers an arbitrary mixture of points with and without the specified two-step path. For proof take the maximum of zero and the truncated cones of height two centered at the witness vertices. Each selected point has height zero, each chosen exposed point has a height-one neighbor, and every height-one point has a height-two neighbor. Use four labels (unselected height zero, selected height zero, unselected height one, unselected height two). For each local star the height must be one-Lipschitz and a height-one center must have a height-two neighbor. Charge 4 to a covered center and subtract 7 for a selected center having a positive neighbor or 5 for any other selected center. This can reward additional exposed points, which only strengthens the claimed lower bound.

The finite certificate verify-partial-exposure.cjs uses the two branches from each (st)^3 hexagon in the tree of hexagons. At a pair with labels (a,b) and previous exterior neighbors (x,y), the four other hexagon labels (c,d,e,f) give local stars (a;b,x,f),(b;a,y,c) and child states (c,d;b,e),(e,f;d,a). Beyond a finite support both roots are neutral, neither exterior neighbor can have height two, and the only charge is four for each adjacent selected exterior neighbor. Min-plus iteration gives the fixed potential on update seven. Of its 256 entries, 120 are finite. The supplied checker verifies every one of the 12,304 local transition inequalities and the neutral boundary inequalities separately, with empty exterior value zero. Induction on finite branch height therefore makes the total charge nonnegative for every actual finite configuration. partial-exposure-potential.json records the integer vector with null for infeasible states.

For each paired subset of the covered superlevel the projected depths are all at least j. A point at projective depth j descends two right steps to depth j−2, at distance at least two from that entire paired subset. Every pair of projective depth strictly above j contributes only signed points counted in t. Replicating the lifts in the cyclic cover as before, the right-neighborhood estimate thus loses at most one half for each such deeper signed point, compared with the sphere-only calculation. Right shares are at most one in all the preceding sums, so the total additional loss is at most t/2. Every singleton has positive projective lift at depth j−1 or j−2, all shortest spellings of that positive lift are pure translations, and its negative lift is in Y. Its inward translation neighbor again lies below every paired right neighborhood. The origin and phase bounds now yield 40·#N[Y]≥81m−19s−20t. Since N[Y] lies in Y together with the preceding signed sphere, this proves the displayed inequality.

For t≥2 its right-hand side exceeds −40 because s≤4. At t=1 the sole deeper signed point must be an unpaired delayed translation invariant under inversion. At j≥6 it cannot lie above the identity. Thus n is even and its exponent is n/2. The parity character at even n forces its delay to be two and its positive depth to be j−1=n/2, since the sole deeper point has depth j+1. At threshold j one sign has only one exponent of magnitude j−1 and at most two of magnitude j−2, so s≤3. This again makes the right side greater than −40. For t=0 use the terminal proof above. The argument counts actual signed superlevels, not upper-tail components assumed individually monotone.

## Direct finite replay

verify-cusp-expansion.py reads the complete physical terminal supports from the earlier independent archive and tests the chart separations using determinant-one integral lifts. On the 285 recorded supports with n≥4, 99 comparisons are certified, 89 among the 187 odd levels. There is full arithmetic coverage at 53 levels. Compared with the earlier two-row criterion, 72 neighborhood bounds increase and nine additional full terminal comparisons are certified. For example, n=835 has 66 true endpoints, with chart counts 44,4,4,4 and lower neighborhood 143; n=955 has 54 endpoints, counts 36,4,2,2 and lower neighborhood 111. At n=813 the lower bound is 511 for 196 endpoints. The width runs use indices through ±1, ±2, ±3, ±4 and ±6; the last three also replay with added reciprocal source rows. In this archive the additional reciprocal-source option did not increase the best lower counts beyond the integer-source runs. Its unrestricted theorem holds independently of that sample. All numerical lower bounds are checked against the independently archived two final signed coefficients wherever available.

IntegerCuspRays.lean proves the integer weighted estimates on arbitrary finite half-lines of arbitrary natural occupancies and the associated signed difference transfers. The universal hexagon argument has its own separately replayable finite certificate. Neither computation is a formal Lean closure of the full unrestricted MO 515077 statement.
