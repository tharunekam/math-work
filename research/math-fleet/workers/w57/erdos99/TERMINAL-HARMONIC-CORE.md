# Hereditary terminal-harmonic contact core

December 7 2026, w57 generation 2. Written mathematics, not Lean-verified. This is a local descent reduction for an ORIGINAL global optimizer. It does not assert that the extracted subset is globally optimal at its smaller cardinality. The noncrossing separation input is the elementary component argument of DIAMETER-PATH.md, also used in the pinned connected reduction (run 47724129547).

## The theorem

Let A be an original finite one-separated global diameter optimizer, of diameter D>1. There exists H contained in A, at the original coordinates, with diameter D and connected unit-contact graph, having the following properties. Let T be the endpoints of all diameter pairs internal to H.

1. H is a local diameter minimizer among labeled one-separated perturbations of H.
2. Every p in H outside T lies in the ordinary two-dimensional interior of the convex hull of its unit neighbors in H. In particular it has at least three unit neighbors, and is strictly interior to conv(H).
3. conv(H)=conv(T); every boundary site of H is in T. If A is triangle-free, H is triangle-free and every degree is at most five.
4. For every nonempty subset W of H outside T, write B for the unit neighbors of W outside W. Then W is contained in the ordinary interior of conv(B). In particular |B|>=3. Consequently each p outside T has three unit paths to three DISTINCT terminals, mutually vertex-disjoint except at p.

The core is hereditary: it is a subset of original sites, not a translated or completed packing. Property 1 concerns local minimality only. The proof works without any assumption on directions, Gram denominators, or regular shells.

## 1. Local minimizer convention and a deletion rule

For a finite labeled one-separated set S of diameter D, local minimality means there is epsilon>0 such that every labeled placement of S with all point movements of norm <epsilon and all distinct-point distances >=1 has diameter >=D. The original A has this property: an improved competitor with minimum distance >1 can be rescaled by the reciprocal of its attained minimum distance, preserving cardinality and further decreasing diameter.

Suppose S is locally minimal and p belongs to no diameter pair in S. Let N be its unit neighbors. If N is empty, deleting p preserves local minimality because all distances from p have strict lower and upper slack, and the diameter is attained by retained sites.

Otherwise suppose p is not in the ordinary interior of conv(N). A supporting or separating line yields a nonzero vector v with (p-q) dot v >=0 for every q in N. For sufficiently small t>0, the new position p'=p+tv has distance strictly greater than 1 to every q in N, since

    |p'-q|^2 = 1 + 2t (p-q) dot v + t^2 |v|^2 > 1.

For every other site, the original strict distance bounds remain strict for small t, including the strict upper bound D for ALL pairs involving p. Choose t also small enough to lie inside the original local-minimality neighborhood. Hold p' fixed. Every sufficiently small perturbation of S minus p that is one-separated remains separated from p' and strictly within distance D of p'. Thus any arbitrarily small improvement of S minus p would extend to an improvement of S inside its local-minimality neighborhood. This contradicts local minimality. The retained diameter equals D because p was not a diameter endpoint. Hence S minus p is locally minimal at its ORIGINAL coordinates.

Importantly, the second-order t^2 term also handles two exactly opposite unit neighbors: moving perpendicular loosens both. Exact preservation of deleted unit contacts is neither needed nor claimed.

## 2. Connected-component reduction for LOCAL minimizers

Let S be any such local minimizer, with D>1. Every diameter endpoint is uniquely exposed in conv(S): for a diameter pair a,b and another point x, (a-b) dot (x-a)>=0 would give |x-b|^2>D^2. Distinct diameter chords without shared endpoints cross, because otherwise the two chords are disjoint opposite sides of a convex quadrilateral and its two diagonals have strictly greater total length than 2D. Unit edges of S have disjoint interiors and no third site on them, by one-separation.

Partition the diameter endpoints by their unit components. Distinct blocks cannot alternate around the convex hull: paths within the respective components would then connect alternating boundary vertices without crossing, impossible by planar disk separation. This includes the collinear case, with only two extreme endpoints. As proved in DIAMETER-PATH.md, successively removing a cyclic interval block of a noncrossing partition gives an ordering and a strict separating line for each removed block versus all later endpoints. Translate component i with velocity -M_i e_i, where e_i points from the later endpoints toward the earlier block, and choose M_i backwards large enough to make the first variation of EVERY cross-component diameter chord strictly negative. This preserves within-component distances; cross-component unit constraints have strict slack, and all originally nondiametral distances remain below D for sufficiently small time.

If no component contains an internal diameter pair, this produces arbitrarily small strict improvements, contrary to LOCAL minimality. There can be at most one component C containing an internal diameter pair: two such pairs would cross (or share a vertex), contrary to planar separation of the components. Subtract the common velocity of C from all translation velocities, so C stays at its original coordinates. At a sufficiently small positive time all pairs not internal to C are strictly below D (and cross-component distances strictly above 1). Choose the time within the local-minimality neighborhood of S. Freeze the other translated components. Any arbitrarily small one-separated diameter improvement of C then extends to one of S, by these finite strict slacks. Thus C itself is locally minimal at its original coordinates and has diameter D. This argument applies to any local minimizer, not just a globally optimal set.

## 3. Finite iteration

Start at A. Whenever a nonterminal violates the interior-convex-hull test, apply Section 1. Whenever the contact graph is disconnected, replace the set by C from Section 2. Recompute the terminal set after each step: previously active cross-component diameter chords may have disappeared, so formerly terminal vertices may be eligible for deletion. Each nontrivial step strictly decreases cardinality, preserves diameter D, and preserves local minimality at the retained original coordinates. At termination the set H is connected and every nonterminal satisfies Property 2. Its convex hull is nondegenerate: if all sites were collinear, no nonterminal could satisfy Property 2, so H would consist of only its two extreme endpoints; these cannot be connected by a unit edge at D>1. Every boundary point of conv(H) is outside the ordinary interior of every convex hull of a subset of H, hence is terminal. The vertices of conv(H) are therefore terminals, giving Property 3. The degree-five bound in the triangle-free case follows from the six-angle equality case as usual.

## 4. Terminal-free subsets and disjoint paths

For any nonempty W contained in H minus T, let B=N_H(W) minus W, the external unit neighbors. Connectedness and nonempty T give B nonempty. Fix any nonzero real linear functional l on the plane. Choose a site w maximizing l on W. Since w lies strictly inside the convex hull of its unit neighbors, at least one neighbor q has l(q)>l(w); otherwise the neighbor hull would be contained in the closed half-plane l<=l(w), contradicting interior. Such q cannot be in W and belongs to B. Therefore

    max_{w in W} l(w) < max_{b in B} l(b)

for every nonzero l. The separating/supporting-line characterization of a convex hull gives W contained in the ordinary interior of conv(B). In particular B contains at least three noncollinear sites.

For a fixed p outside T, adjoin an auxiliary vertex z adjacent to every terminal. There is no vertex separator of size at most two, excluding p,z, disconnecting p from z. Otherwise the component W of p after deleting the separator is terminal-free (a retained terminal would connect to z); its external unit neighbors in H are all in that separator, contradicting |B|>=3. The vertex version of Menger's theorem supplies three internally vertex-disjoint p-z paths. Remove z and truncate each path at its first terminal. These are three unit paths with distinct terminal endpoints, pairwise disjoint except for p. Equivalently, every interior site lies in a region with at least three independent terminal attachments. A nonterminal pendant subgraph, or any terminal-free region attached through at most two sites, cannot survive this reduction.

A second consequence is a discrete maximum principle: for each nonterminal choose strictly positive barycentric weights on all its unit neighbors summing to one and representing its position. Such weights exist by the interior condition (subtract a sufficiently small equal positive weight from each neighbor and represent the remaining interior point by nonnegative weights). The resulting finite Markov chain, absorbing at T, hits T almost surely, since each nonterminal has a positive-probability path to T and a finite uniform block length/probability can be chosen. Iterating the barycentric identity expresses every nonterminal position as the expected terminal position at absorption; boundedness gives the limit. This is a coordinate representation, not an arithmetic integrality statement; weights can be arbitrary real numbers.

## 5. Scope and next use

The result extracts a local-minimum contact core of an individual original optimizer. It makes no replacement-minimizer assumption, and every exact unit triangle in H would be an exact triangle in A. It does not prove that H has a triangle, or that H has enough sites for the n/19 or n/14 global packing estimates. In particular the nonunit matching can involve discarded sites. The native original chord-count theorem has global-optimality hypotheses; do not automatically apply it to H. A possible next step is to formalize the hereditary local-minimality interface and test whether its terminal attachment and local stress conditions suffice for a chord-count or rigidity estimate, without invoking global optimality of H. No new Lean, kernel, or official submission claim is made. Menger is a classical graph theorem used only in the written path corollary; Sections 1-3 are independent of it.
