# Folded-line masks: several genuine four-point fibers at one pin

Research only, exact root open. This continues the generation-97 distributed triples with smaller individual target modulus than the bilateral translation modulus.

## Construction and exact formula

Normalize by the common Gaussian factor g of norm S. In one fully erased type pair the pin color is in P Z² and target color in L Z², with odd coprime P,L. Exchange the roles for the reverse direction. Let t,x0,y0,j,s be integers, L>0, D=L²+t², and set

  a_s = (L*x0+t*y0+D*s, 0),
  b_j^± = (L*(x0+2L*j), ±L*(y0+2t*j)).

Translate both by the same vector in M Z², M=2PL, and then multiply by g. Direct expansion gives the exact squared label

  |g(a_s-b_j^±)|² = S D [L²(2j-s)²+(y0+t*s)²].

In particular j and s-j, with both signs, give four equidistant targets whenever the four points are distinct. For distinct j, k the x coordinates differ because L>0. For each reflected pair require y0+2tj ≠ 0. The construction does not use a common full 2PL patch for all four targets: the target line increments may have modulus 2L only. If x0 is chosen by L*x0+t*y0 ≡0 (mod P), and s is divisible by P, the pin lies in P Z². The exact parity and Gaussian prime statuses must still be filtered; they are not consequences of the scalar congruence. In the sparse experiment use s=0, choose x0 with pin-color parity and y0 odd, and take several valid symmetric pairs j,-j. The quarter-turn closure preserves each designated fiber at its four rotated pins. All other relative phases and all other types are included in the actual complete palette.

The square-completion identity proves the same-line restriction: for a fixed s, two indices j,k give equal labels iff j=k or j+k=s. Thus at most four points from this folded line pair are in any pinned fiber. Distinct symmetric pairs give distinct distance labels.

## Attained inter-pin collision restriction

If labels at (s,j) and (u,k) are equal, cancel positive SD and rearrange:

  L² | t(s-u)(2y0+t(s+u)).

Let I,J be finite nonempty index sets for pins and target representatives on one folded pair of lines. For a fixed s there are at least ceil(|J|/2) actual labels. Define C as the maximum multiplicity of (y0+t*s)^2 mod L² on I. Different residues have disjoint actual palettes, so

  K >= ceil(|I|/C) ceil(|J|/2).

This is an attained-palette lower bound for this subconfiguration, not an arithmetic envelope. If |y0+t*s|<L for all s, t≠0, then C≤2 because the integer squares are in [0,L²) and a given square has at most two integer arguments. In the general unit case, assume L odd, gcd(t,L)=1 and gcd(y0+t*s,L)=1 for all s. If s ranges over an integer interval of width W, then

  C <= 2^omega(L) (floor(W/L²)+1).

Indeed for a prime power p^e exactly dividing L, equality of two unit squares modulo p^(2e) forces their arguments to be equal or opposite mod p^(2e), since p odd prevents both their sum and difference being divisible by p. The Chinese remainder theorem gives at most 2^omega(L) residue classes mod L²; multiplication by t is invertible there. Each such class has at most floor(W/L²)+1 members in the interval. The unit hypothesis follows for actual exclusive scalar statuses when t is a unit mod L, because the pin x coordinate mod L is t(y0+t*s). No root conclusion follows. Also any cloud supported on h straight lines has at most 2h targets per nonzero distance at any fixed opposing pin, so a positive proportion of points in O(1) such lines is itself incompatible with the root. One needs many varying folds or another geometry; these finite constructions are only mechanisms for distributed coincidences.

## Exact finite data

Inputs are generation 97 distributed-triples.json, pinned at d44acf9e5aedaa950d36cb52bb98756bea670551. Same two skewed blocks [5,13,17,786433] and [101,109,113,1000000009], P=1417, L=1921, g=-19+12i. Fixed prior maximum squared radii for n=128,256, no enlargement. Both colors have four exact row-column types with equal orbit quotas.

* folded-lines.js tests contiguous signed indices, 4608 motif proposals and 264 complete bilateral candidate pairs. At n=128 K=3653 vs 3714, type-0 K=128 vs 197, 4 pins each color have a four-point fiber. At n=256 K=14769 vs 14830, type-0 K=664 vs 733.
* folded-sparse.js permits skipped invalid symmetric index pairs, 11520 motif proposals and 512 complete bilateral candidate pairs. At n=128 K=3673 vs 3714. At n=256 K=14681 vs 14830, type-0 K=544 vs 733. Four pins in each color have THREE distinct four-point fibers each (24 fibers total over the two colors). Parameters for representative pins: (q,t,y0,x0)=(3,8,29,112) and (3,6,33,69), step 1, no translation. All other points are actual valid quota fills; every edge of the complete palettes was counted. This is not better than generation 97's 14627 triple construction at n=256 or its 13884 affine-grid result under a different cap. It is a genuinely different multiplicity mechanism, improving its own controls at equal radius.
* Motifs used the worker-selected finite coefficient windows, greedy symmetric-index selection, two motif directions, shortlist length and nearest-point quota fills. Counts are not global optima. Some candidates and saved configurations repeat. The fixed eight-prime pattern has no growing weighted prime mass, and the completed n=256 mask is far above n/sqrt(log n).

## Review and verification

Separate replay from committed coordinates uses expanded dot products, independent Gaussian dot/cross divisibility tests and exact integer arithmetic, verifying size/disjointness, parity, exact statuses, both-block coverage, primitive spectrum, physical radius, complete K, all sixteen type-pair K, and every pin multiplicity. 393216 mixed edges over nine saved entries (six distinct configurations), 28672 type checks, 786432 shared-prime tests. 18 designated labels / 72 actual witness edges including the repeated multi-objective record, 366795 synthetic square identities and paired collisions, 76530 exact modular collision checks. Replay confirms 24 attained four-point fibers in the n=256 sparse configuration, not just a residue count. Same-worker separate implementation, not external human review. No Lean compilation is claimed for the new algebra interfaces. The previous 501-declaration research checker is still queued, aggregate source unchanged. No official root checker or publication.

Next: share reflected lines across several distinct pin positions and translate them to many non-collinear phases; evaluate how the modular inter-pin separation and line-count obstruction constrain that route. Retain exact all-mixed-pair palette and fixed-positive-proportion epsilon/H criterion.
