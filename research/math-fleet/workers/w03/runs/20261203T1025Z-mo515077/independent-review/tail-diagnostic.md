# Independent audit of four finite tail diagnostics

The archived data confirm two increases inside an individual quotient tail component on the first step after a global maximum. At \(n=40,d=17\) the largest component gains 97 and the sphere loses 117. At \(n=193,d=28\) the largest component gains 2,264 and the sphere loses 23,891. Any proof requiring every component to shrink at the peak fails at these levels. The even-level rank condition begins after the peak in both even examples. The finite diagnostics do not resolve the registered universal assertion.

## Verification from the saved distances

I checked all source, reference, summary, compressed-distance, decompressed-distance and per-radius hashes bound by the [diagnostic receipt](../tail-diagnostic/results/receipt.json). Recompiling the diagnostic with its recorded flags reproduced its binary hash. The quotient indexing header is byte-for-byte the reviewed prefix of the earlier quotient computation. The separate [label verifier](tail-label-check.cpp) used this right-generator indexing to certify every saved distance without performing a distance search. In all four archives the identity is the unique zero, adjacent labels differ by at most one, and every positively labeled vertex has a neighbor of label one less. The first two properties lower-bound the length of every word reaching a vertex by its label. Repeated predecessor steps give a word of that length. Thus the stored byte is the exact distance at every vertex.

I independently counted the quotient, translation and rotated-translation histograms directly from these certified labels, and reconstructed the full-group histogram with the signed lift identity. All four vectors matched the archived full/quotient crosscheck at each modulus. The [machine receipt](tail-review-receipt.json) records the checked inputs and results.

The original program traverses connected components by stack search. The independent check used disjoint-set unions, inserting each surviving \(t\)-edge and each unoriented \(s\)-edge of the induced tail. For each resulting component, it counted degrees at the individual vertices and divided by two for the edge count. It counted complete-face incidences at vertices and divided by six for the face count. It recovered covered, shared, horizontal and covered-horizontal pair counts by summing endpoint incidences and dividing by two. This reproduced the complete archived multiset of 15-entry signatures, with all multiplicities, at 21 radii.

| Modulus | Nonempty radii crosschecked from saved rows | Radii with separate disjoint-set reconstruction |
|---:|---:|---|
| 5 | 10 | 0–9 |
| 40 | 29 | 0, 17, 23, 24 |
| 193 | 43 | 28, 30, 33, 37 |
| 194 | 41 | 28, 29, 32 |

The separate [audit driver](review-tails.py) also verified every reported aggregate, component order, Euler inequality and summary threshold against the signature rows at all 123 radii. The four radius-zero rows describe whole graphs. The 119 positive-radius rows are the ones to which the terminal inequality applies.

## Face and bound conventions

The code computes the right action \(r=st\) by following \(s\) and then \(t\). The oriented face corner triples are \(v,vr,vr^2\), and each is paired with its right \(s\)-neighbor. Each orbit gives one face. Its minimum vertex distance across all six corners is precisely its last radius of membership in a tail. Each private oriented \(t\)-edge is \(vs\to vr\), determining its unique face from its initial endpoint. The two faces through \(\{v,vs\}\) are those defined by \(v\langle r\rangle\) and \(vs\langle r\rangle\). The diagnostic checks these global incidences. A complete face has all six vertices in the induced tail, so it belongs to a single component.

For each connected component the ordinary graph cycle rank is \(\beta=E-V+1\). Private \(t\)-edges make all complete face boundaries independent over \(\mathbf F_2\), hence the filled rank is \(\tau=\beta-F\). If \(e_A\) counts \(s\)-pairs shared by two complete faces, the number covered is \(3F-e_A\). A horizontal pair here has **both** endpoints in \(L_{d+1}\). Only covered horizontal pairs contribute to \(J\). With \(b_i\) counting degree-\(i\) vertices at the boundary \(L_d\), the reported upper bound is \(2\tau+e_A-F-2+b_0+J\), as in the reviewed theorem. I checked the exact degree formula for every positive-radius class and the inequality between the actual change and the bound. For even levels all horizontal counts vanish. The original program correctly exempts radius zero from that test.

## Peaks and limits of the method

| Modulus | Quotient peak | Full peak | First tail with all ranks at most one | First tail with all ranks zero | First suffix with nonpositive summed bounds | First suffix with every local bound nonpositive |
|---:|---|---|---:|---:|---:|---:|
| 5 | 4–6 | 4 | 7 | 8 | 7 | 7 |
| 40 | 17 | 17 | 24 | 24 | 23 | 24 |
| 193 | 28 | 28 | 33 | 33 | 30 | 37 |
| 194 | 28 | 28 | 32 | 32 | 29 | 30 |

At 40 the unique largest component at 17 has \(13{,}528\) vertices, \(\tau=1{,}716\), and boundary counts \(2{,}289\to2{,}386\). The other 201 components have total change \(-214\). At 193 the unique largest component at 28 has \(1{,}815{,}934\) vertices, \(\tau=197{,}693\), and boundary counts \(553{,}654\to555{,}918\). The other 20,232 components contribute \(-26{,}155\). At 194 the actual changes at the peak are all nonpositive, but the summed bound is \(127{,}288\) against actual change \(-73{,}879\).

The odd-level rank thresholds only measure homology. For example, at \(n=193,d=33\) every component has \(\tau=0\), while three components still have positive local bounds. One has \(V=20,E=21,F=2,J=4\), boundary counts \(10\to8\), and upper bound \(+1\). At \(d=28\) the summed bound is \(430{,}053\), with \(J=41{,}639\). Even formally setting \(J\) to zero would leave \(388{,}414>0\). Thus an estimate reducing only that term cannot settle the peak step through this bound. Larger cancellations across components remain relevant and the general early-to-terminal transition is unresolved.
