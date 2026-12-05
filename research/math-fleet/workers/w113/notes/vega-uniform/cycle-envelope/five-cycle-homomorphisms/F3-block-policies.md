# An explicit original half for every support mapped to the eight-vertex Andrásfai graph

For \(F_3\) use the vertices \(\mathbb Z/8\) and the 12 undirected edges of differences 3, 4 and 5. Write \(a_i\ge0\) for its normalized weights, and \(\delta=\min_i a_i\). The following deterministic choice produces a half of unordered energy at most \((2-\delta)^2/200\).

If any three consecutive vertices have mass at least \(1/2\), fill those three in cyclic order up to a total of \(1/2\). They are independent. Otherwise put \(B_i=a_i+a_{i+1}+a_{i+2}+a_{i+3}\). Choose \(i\) from each pair \(i,i+4\) for \(i=0,1,2,3\) when \(B_i\ge1/2\), and choose \(i+4\) otherwise. The following are the only two cases, up to cyclic rotation by \(k\). Choose the largest of the four indicated scores, breaking ties in the displayed order.

| High starts before rotation | Four choices before rotation | Coefficients in the weighted sum |
| --- | --- | --- |
| \(0,1,2,3\) | \(L_0,L_1,L_2,R_2\) | \(6,3,2,5\) |
| \(0,2,3,5\) | \(L_0,R_2,L_3,R_5\) | \(3,2,2,3\) |

Here \(L_i=a_i+2a_{i+1}+2a_{i+2}\) and \(R_i=a_{i+3}+2a_{i+1}+2a_{i+2}\). Their literal identity coefficient vectors are \((6,15,20,20,14,5,0,0)\) and \((6,6,6,6,8,6,6,6)\), respectively. The first vector equals \(6B_0+9B_1+5B_2\) coefficient by coefficient. The second equals \(6\sum_i a_i+2a_4\). Consequently the winning score is at least \(5/8\) in the first case, and at least \((3+a_{k+4})/5\) in the second. Both are at least \((3+\delta)/5\) since \(\delta\le1/8\).

For the winning \(L_i\), fill vertices \(i,i+1,i+2\) to capacity and put the residual \(r=1/2-a_i-a_{i+1}-a_{i+2}\) at vertex \(i+3\). A winning \(R_i\) instead fills \(i+1,i+2,i+3\) and locates the residual at \(i\). In either case let \(b\) be the capacity of the filled outer endpoint. The selected energy is \(br\), and the exact square identity is
\[
 (1-\mathrm{score})^2-8br=(b-2r)^2.
\]
The chosen block is high and its two triples are low, giving \(0<r\le a_{\rm pivot}\) and \(1-\mathrm{score}=b+2r\ge0\). This proves the stated bound. The table's eight rotations per row cover all 16 transversals without requiring a reflection. Under the vertex reflection \(j\mapsto k-j\), block start \(i\) changes to \(k-i-3\) and \(L,R\) are exchanged.

## Original graph

The independent checker solves the finite homomorphism decision problem for both targets on all 8,192 original supports. It propagates color domains after fixing one occupied vertex to label zero by target transitivity. Direct search returns 8,072 \(F_3\) supports and 7,638 \(C_5\) supports, and recovers all 27 inclusion-maximal \(F_3\) supports. Each stored \(F_3\) map passes all of its source-edge tests, with 1,068 directed checks across the 27 maps. Sizes \(8,9,10,11,12\) account for \(80,185,136,32,1\) of the extra 434 supports.

Deleting label 4 of \(F_3\) gives the \(C_5\) map \((0,2,2,4,-,1,3,3)\). The eight rotations pass all 72 remaining undirected edge tests. Each of the 645 incidences between an extra support and a maximal registered map hits every one of the eight classes. Thus a weighting with that exact positive support has \(\delta>0\) on the quotient. If \(m\) is the least positive original vertex weight, then \(\delta\ge m\), yielding the explicit original saving \(m(4-m)/200\) below \(1/50\). Pull the selected class mass \(s_j\) back to a vertex of weight \(w_v\) as \(w_v s_j/a_j\) on a positive class. Set the amount to zero on empty classes. This gives an original half because capacities and total mass are preserved and every positive original edge is counted in the quotient upper bound.

The checker also builds a literal selector on every nonnegative integer profile with total from 1 through 12, covering 125,969 profiles and all 16 transversal patterns. An additional exact profile exercises the right-endpoint branch of the consecutive case. On all 645 extra-support/map incidences, it pulls back both a uniform and a nonuniform original weighting using exact common denominators and evaluates the 28 original edges directly. Each of those 1,290 original halves satisfies the strict gap. The universal argument is the symbolic score identity and original graph homomorphism, including arbitrary real weights. Run `node verify_f3_block_policies.mjs` beside `f3-block-policies.json` for the complete finite readback.
