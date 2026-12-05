# Unconditional doubling of the zero-entry surface at every sufficiently large prime

Let p>250632 be prime, and let Z_p consist of the projective matrices in PGL₂(F_p) having at least one zero entry. Take the closed neighborhood using the identity and all six actual operations of multiplying on the left or right by s,t,t⁻¹. For EVERY subset X⊂Z_p,

    |N_closed(X)| ≥ 2|X|.

The bound is sharp by the 18-point integral subset with exactly 36 closed neighbors in zero-entry-congruence-mask.md. The proof constructs one fractional allocation for every input at once. It applies to both determinant classes in PGL₂ and therefore restricts to the projective SL₂ group.

For ANY n divisible by such a prime p, take a set of original signed matrices whose reductions modulo p each have at least one zero entry. Applying the same allocation to each signed matrix gives identical doubling in the original marked metric: for each fixed operation and each physical target there is a unique possible source. Summing the residue allocations thus bounds each physical target's load by one. In particular any signed terminal sphere with this support has g_D≤g_(D−1), irrespective of its size or of n/p. These assertions are additional to the directly certified finite bases 11,13,…,99 and their multiples. They do not impose the zero-entry restriction on the registered open problem itself.

## Incidences of projective transformations with small rational points

Regard a matrix as an action on the projective line, so membership in Z means at least one incidence from {∞,0} to {∞,0}. Set S={∞,0,1,−1,2,−2}. Let T be the union of S and all its left images under s,t,t⁻¹. Let U be the analogous one-step enlargement of T. Their sizes are respectively 6,10,16. The supplied exact verifier lists their rational points, using s(x)=−1/x and t(x)=x+1. For p≥17 all 16 points reduce distinctly: the largest absolute determinant of two of their primitive coordinate vectors is 13.

Call a zero-entry source ordinary if it has at most two incidences between U and U. At y=L g R, with at most one left or right marked step, any T-to-T incidence of y pulls back to a U-to-U incidence of g, since g(Ra)=L⁻¹b whenever y(a)=b. The source type records its partial map on the six S points. Assign its outgoing integer weights for the operations

    identity, left s, right s, right t, right t⁻¹, left t, left t⁻¹

according to the 102-row table in verify-zero-mask-rational.mjs. A row has total weight at least 43. For every target with at most two T-to-T incidences the combined weight is at most 17. The latter is a fully finite, exact verification independent of any sample field: enumerate all partial bijections with one or two pairs on the ten T points. For each target pattern and each inverse operation pull back the pairs, restrict to S, and retain only cases containing a base zero-entry incidence. There are 394 distinct nonempty target rows. The verifier checks all with integer arithmetic. A target of any ordinary source necessarily has one of the enumerated patterns. Thus the ordinary sources alone can be allocated demand 43/17. In the final patch we use 2w/43 for a table entry of weight w, leaving spare target capacity.

## The finite rational exception set

Every nonordinary point is determined by three incidences on U. One can choose the first incidence among the four possible base pairs witnessing a zero entry, and choose the other two distinct U points and their ordered distinct images. Three distinct source and image points determine one element of PGL₂ over a field. Interpolate it as a primitive integer matrix, using the two-by-two determinants in the verifier. After projective normalization the exact rational list contains 49,170 distinct matrices. Its maximum entry magnitude is 156 and its largest absolute determinant is 11,088. All possible exceptional points over p≥17 are reductions of this list because the three chosen points and their images stay distinct.

The exact 102 source/394 target certificate alone already gives demand 43/17 off this fixed list at every p≥17. For instance, a signed high set of zero-entry matrices has at most 98,340 potentially exceptional signed points when n=p, so signed terminal descent follows for all such spheres of size at least 469,847. The following patch removes that numerical size condition at p>250632.

## Closing the exceptional patch

Take all 49,170 rational exceptional sources. Their seven operations reach 218,604 distinct rational projective targets. For each reached target y and each incoming operation, reconstruct the unique potential rational source. If it is an ordinary zero-entry source outside the patch, reserve twice its tabulated weight, at denominator 43. There are 183,074 distinct outside sources of this kind. A source with no zero entry needs no reservation.

The files in zero-mask-patch/ give an explicit integral flow for all the patch sources after these reservations. Rows are ordered by the lexicographic order of the four entries of the normalized primitive rational matrices. The seven characters in a row are the seven integer edge amounts in the stated move order. The alphabet and decoding are given in the verifier. Each patch source sends exactly 86 tokens, and every rational target receives at most 43 tokens after including all reservations. This supplies exactly two units per patch source. The 4,228,620 tokens were found by integral maximum flow; verifying the stored rows does not solve a flow problem or depend on the search implementation.

The largest absolute entry among every normalized matrix in the patch, its targets and their inverse-step contacts is 354. At any prime p>2·354²=250632 each stays nonsingular and distinct rational directions among them remain distinct modulo p. Indeed a nonzero determinant or a two-by-two cross-product minor of their four-vectors has absolute value at most 2·354². A nonzero entry cannot vanish there either. The small S-to-S incidence tests on those contacts also agree with their rational tests, since the source and target projective coordinates have magnitudes at most two; the corresponding nonzero bilinear expressions are far below this bound. If a modular source sends an edge into a patch target it is that inverse operation on the reduced rational target, so the complete reservation check covers it. Outside the patched targets the ordinary bound suffices. For a nonnegative allocation, summing the demand of X and the capacities of its closed neighborhood proves the claimed inequality.

Run node verify-zero-mask-rational.mjs beside the eight stored token files to check the ordinary rational inequalities, the interpolation, every exceptional source's total, every target and reservation, and the height bound. The verifier output is recorded separately. This is an exact arithmetic certificate in JavaScript, not a claimed Lean kernel proof of the complete registered problem.
