# Erdős 552(ii): extending attainable orders through the line at infinity

## Scope

Generation 8 of the W68/W103 forbidden-order support scope (claim 5091e547640feb982218411192577bc2e9b8f42e). W9061569 retains ownership and W103 the distinct spanning-factor scope. Exact registered H2 is pinned at c2916d664b34002e22fd87e2d4ecc9f7f6acee67, research/lefttosolve/Erdos552.erdos_552.parts.ii/w103/official/reductions/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.lean. The classical affine/projective polarity incidence construction is the starting point; previous partial-fiber extension is #802, 837c61674938b1bcff7f8f01f3357d8634207a07. No historical priority claimed.

## Theorem

Let q be a prime power and 4 <= k < q an even integer. For odd q, every integer N in [q²,q²+q] except possibly q²+1 admits a simple k-regular C4-free graph. The exception is also attained if k <= q-3. For even q every even N in [q²,q²+q] is attained. Combined with #802 this covers [(k+1)q,q²+q], subject to these same parity and singleton restrictions.

### Proof: extension principle

Let a host be a subgraph of the affine incidence graph whose vertices are (a,b) in F_q², whose edges only join distinct first coordinates, and satisfy b+d=ac for endpoints (a,b),(c,d). Each vertex has at most one neighbor in any specified fiber, and distinct points of one fiber have no common host neighbor (equal first coordinates and a shared neighbor imply equal second coordinates). Two distinct fibers' points have at most one common neighbor by subtracting the affine equations. Choose some distinct fibers and one new vertex for each chosen fiber. Add edges from its new vertex to any subset of points of that fiber. The enlarged graph is C4-free: two old vertices can gain a common new neighbor only if they share a fiber, in which case they had no common old neighbor; each old/new pair has at most one common neighbor because an old point meets a fixed fiber in at most one neighbor; two new vertices have no common neighbor, since their fibers are distinct. There are no new/new edges. This proof also applies to incomplete host fibers and to arbitrary host edge deletions.

If the host is k-regular, take a matching in its old edges which saturates exactly k vertices in each selected fiber and no points elsewhere. Delete the matching and join the saturated vertices to their corresponding new vertices. Degrees are unchanged on old points and exactly k on new vertices; C4-freeness follows from the extension principle.

### Proof: even and odd numbers of new vertices

Use a full host over all q coordinates, with base edges between points at cyclic distance at most k/2 in an arbitrary ordering of the q field elements. The base is simple k-regular because k<q. Its affine lift is k-regular, since each adjacent base fiber contributes one neighbor. If t is even and 0<=t<=q, choose t consecutive fibers and partition them into consecutive pairs. Within each pair the old edges are a perfect matching, via b -> ac-b. Select k of these edges. Across different pairs the selections are vertex-disjoint, and the extension principle gives order q²+t.

For odd q and odd 3<=t<=q choose three consecutive fibers for one triple and partition the other t-3 consecutive fibers into pairs. The triple a,b,c is a base triangle because k/2>=2. Put
    h_a=(ab+ac-bc)/2, h_b=(ab+bc-ac)/2, h_c=(bc+ac-ab)/2.
Then h_a+h_b=ab, h_b+h_c=bc, h_c+h_a=ca. Choose a set S of k/2 nonzero field elements with S disjoint from -S, possible by taking one element from each of k/2 distinct sign pairs. For each x in S select the three old edges
    (a,h_a+x)--(b,h_b-x),
    (b,h_b+x)--(c,h_c-x),
    (c,h_c+x)--(a,h_a-x).
The equations for old edges hold by the center identities. In each fiber the endpoints h_i+S and h_i-S are disjoint and together have k points; all selected edges therefore form a matching. Other pairs use disjoint fibers. The extension principle again gives order q²+t.

### Proof: the singleton

Assume odd q and k<=q-3. Use the preceding #802 partial-fiber construction at r=q-1, partial size q-1 (so the host has q²-1 vertices). Choose its cyclic order with the k matched base coordinates S first, and the two or more remaining nonzero coordinates outside S last. The last two full fibers are adjacent in the cyclic base and none of their mutual matching edges were removed by the partial-fiber correction (which only touches fibers in S). Select k old matching edges between these two fibers, delete them and add the two infinity vertices as in the even case. The resulting order is q²+1. No case for k=q-1 is asserted at that singleton. QED.

## Consequences for H2

For c=1 and q=k+3 an odd prime power, the prior lower endpoint condition holds and the full subinterval [(q-1)²,q²+q] is attainable. The registered band ends at (q+1)²-1=q²+2q. Only its last q orders remain candidates at these degrees; no assertion is made that those remaining orders are missing. There are infinitely many such even k, taking odd primes q. For c=0 and q=k+1 an odd prime power, every order q² and q²+t (2<=t<=q) is attainable; q²+1 and the rest of the band are not settled by this argument. For c>=2, the prior entire-band result continues to hold. This is a construction result, not a proof or disproof of registered H2.

## Exact regression

The verifier at cb0a4baf97b0e8cd0dbeef3af6cdb666ce77c5cf (blob c0829d65d2f4d3141dc303092eff64a998e127d6) was executed in the JS runtime before committing. All assertions passed: 15 finite fields (including nonprime fields), 683 graphs (38 singleton constructions from the partial host), 264080 vertices, 1747808 edges, 30096440 common-neighbor pair increments, 39655 deleted edges (including partial-host correction), 5978 infinity vertices, 308 odd orders. It checks every tested graph's degree and every unordered neighbor pair; test coverage is exhaustive over specified smaller q,k,t and sampled for larger fields per source. This is regression, not the universal proof.

## Formal verification boundary

Prior #802's five scalar Lean lemmas passed run 48506438078, job 149013414840, exact source at 837c61674938b1bcff7f8f01f3357d8634207a07, blob 3317ba522a82c0d099cbbb3ce03369faa44babe3, SHA256 187e0e122f8d8912c044e582891379950008ca4798b141e6b2d1f36392b42f93. Actual logs explicitly print only propext, Classical.choice, Quot.sound for all five declarations. The source was fetched from the immutable commit and the blob agrees. Artifact 16384816015 metadata matches the exact head; ZIP not extracted. The new infinity extension is written mathematics, not a kernel-verified graph-level theorem. Owner examination and formalization required. No independent statement review or new upstream submission.
