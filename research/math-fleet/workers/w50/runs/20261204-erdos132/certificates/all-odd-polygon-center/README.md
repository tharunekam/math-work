# Every odd regular polygon and its center

Let q≥5 be odd. Suppose a finite planar set S contains every vertex of a regular q-gon and its center. Normalize the center to 0 and the original polygon to the complex q-th roots of unity Rq.

**Rigidity.** If S determines at most q+1 positive distances, then for some real scalar b,
```
S ⊆ {0} ∪ Rq ∪ b Rq.
```
Consequently |S| ≤ 2q+1, with equality attained by the regular 2q-gon with its center.

**Erdős 132 consequence.** If q+1 ≤ |S| ≤ 2q+4, at least two distinct distances occur between one and |S| times each on unordered pairs. There is no prior restriction on the number of distances or on the locations of the other sites in this conclusion.

Write q=2m+1. Work with squared lengths, so equality of labels and unordered-pair multiplicities are preserved. The core has m positive circular chord labels and its radial label 1; for odd q these are distinct. Let O denote this set. Only m+1 distinct new labels are permitted under the rigidity hypothesis. The proof for q≥73 is uniform. The remaining 34 orders are covered by a single independently replayable exact calculation.

## Torsion intersection estimate

Beukers and Smyth, *Cyclotomic points on curves*, §4.1, bound the number of roots-of-unity pairs on a Laurent curve of Newton polygon area V by 22V unless it has a torsion-coset component. This theorem permits arbitrary complex coefficients. A squared-distance row on a regular angular orbit has the form a+B(αx+conjugate(α)/x), with B>0 and |α|=1, including the harmless choice of phase for its sign. Equality of two such rows gives a Laurent polynomial supported on (±1,0),(0,±1), and possibly (0,0), of area 2. A torsion-coset component can be parameterized (ξt^u,ηt^v), where ξ,η are roots of unity and u,v are not both zero. If |u|≠|v| the term at the largest absolute exponent cannot cancel, including when one exponent is zero. Otherwise |u|=|v|>0, the constant terms must agree and cancellation of the extremal coefficients forces equality of the two positive amplitudes. With different (constant,amplitude) parameters, there are at most **44** torsion presentation pairs over the entire two rows. Source: https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf . The W50 note `notes/regular-core-torsion.md` already recorded the raw 44 estimate; the odd-order counting and orbit conclusion here use it.

## Every outsider is axial

A noncentral observer off all reflection axes has q distinct spokes to the ring: two identical spokes would put it on the perpendicular bisector of two ring sites, one of those axes. Under the palette cap at least m of the q spokes are old. For radius different from one, at most 22 can be old circular chords by the torsion estimate, because every positive old chord has two inverse presentations. At most one further spoke in an injective row can realize the radial label 1. At radius one, a noncore site on the unit circle cannot see an old chord: its endpoints from any given core vertex at that chord distance are themselves vertices. These bounds exclude a nonaxial outsider for m≥36.

Every nonzero point on a reflection axis can be rotated by a unique q-th root to a signed real parameter b. Uniqueness uses odd q, so −1 is not a rotation of order dividing q. One signed parameter represents exactly one rotational orbit. For b on that axis its angular spoke bank P_b has m+1 values 1+b²−b(x+x⁻¹), x∈Rq. Exactly one of the values has a single angular presentation, and each of the other m has two.

## Two radial parameters cost too many labels

When |b|≠1, each positive old circular chord has two presentations. If u different values in P_b are old chords, there are at least 4u−2 torsion pairs, allowing for the lone singleton in P_b. Therefore u≤11. Including the radial label gives |P_b∩O|≤12. For a noncore observer with |b|=1 the only possible parameter is b=−1. Its row contains no old circular chord, so the same upper bound holds.

When |b|≠|c|, the two spoke rows have unequal constant terms 1+b² and 1+c². Each common value normally gives four torsion pairs. The singleton in either row costs at most two such pairs, even if the exceptional values coincide. Thus 4|P_b∩P_c|−4≤44 and |P_b∩P_c|≤12. For b=−c the two angular banks are disjoint: an equality x+x⁻¹=−(y+y⁻¹) for x,y∈Rq would require x=−y or x=−y⁻¹, impossible for odd q.

Two distinct noncore signed parameters would therefore require at least 2(m+1)−12−12−12=2m−34 distinct fresh labels. For m≥36 this exceeds m+1. All noncore sites belong to a single b Rq. A regular 2q-gon and center realizes the maximum 2q+1 with at most q+1 lengths, as its edges have q chord lengths and the center contributes at most one.

## Rare distances for arbitrary subsets of the second orbit

Let k≥1 sites of b Rq be occupied, with |b|≠1. At most 11 of the m+1 angular spoke values are chords of the full original ring. At most 11 are chords of the full second ring, by scaling by b⁻² and applying the same estimate to the observer 1/b against the unit ring. Deleting the two possible center-spoke values 1 and b² removes at most two more. All other surviving angular labels occur only on pairs between the rings. For each second-orbit site there are at most two partners on the first ring at any such length. Their multiplicity is therefore at most 2k ≤ q+1+k. There are at least m−23 such labels, already at least two in the entire large-order range. If b=−1 the two circular parts lie on the same unit circle. Away from the center-spoke length, each circular vertex has degree at most two at any given label, so the realized original chord distances are rare. Without a second orbit all original labels already have multiplicity q.

## Small orders and the final even population

For every odd q=5,…,71, the executable reconstructs the nonaxial positions and eliminates incompatible radial pairs. The method through order 35 is documented in `../odd-polygon-center-through-35/README.md`. Exactly the same argument applies to all remaining orders; the 34 individual splitting primes, candidate counts and lower bounds are in `receipt.json`. The characteristic-zero fields use exact BigInt polynomial coefficients and all finite-field product bounds are checked. The combined replay covers 32,829 candidate radius representations, 15,789 common-root tests, 3,464,216 Cartesian residues plus the two direct small-order reconstructions, and 1,762,341 radius/population frequency checks. All survive criteria as stated: no two different radii coexist, and every tested nonempty occupancy has at least two mandatory rare labels. Cases with fewer sites in the second ring use bounds on cyclic step counts and require no genericity or complete secondary orbit.

If |S|≤2q+3 and the two-rare conclusion failed, the elementary pair budget would give D≤floor(|S|/2)≤q+1. The preceding structure and frequency bounds give a contradiction. At |S|=2q+4 the only extra possibility is D=q+2. Then the total number of pairs equals (D−1)(|S|+1)+1, forcing one singleton label and all others of multiplicity |S|+1. Every old length already has at least two witnesses on the marked core. Delete an outside endpoint of the singleton. The remaining 2q+3 sites still contain the marked core and have at most q+1 lengths, which exceeds the proved maximum size 2q+1. The physical protected-deletion proof is separately sourced at d7008755c7833ba22e6f7fba763cc84bab82c71a.

Run `node verify.mjs` and compare to `receipt.json`. These two all-order conclusions are conventional mathematical proofs using the published torsion theorem and finite exact certificates. The Lean budget module proves the indicated counting implications from their torsion-pair hypotheses; it does not replace the Beukers–Smyth theorem or give a stock certificate for the whole all-order theorem. The arbitrary-configuration finite Erdős problem remains open.
