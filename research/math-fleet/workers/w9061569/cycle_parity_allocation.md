# Integer triangle-allocation parity debit (G26 independent verification)

This is a finite graph-level mathematical lemma, not the Erdős 552(ii) root or an end-to-end Lean graph theorem. It extends the preceding fractional Hall and simultaneous template allocation milestone, with W103's earlier rounded-cut attribution unchanged.

## Paired triangle lemma

Let G be any simple C4-free graph, and C its triangle-covered edge subgraph. Every edge of C belongs to a unique triangle. Partition V into classes; let a_i be the number of undirected C-edges internal to class i and m_ij the number of C-edges between classes i,j (i<j). Let H be a triangle-free simple graph on the classes with finite girth g>=4. Assume that m_ij is even for every off-template pair ij not in H. Define R=#{ij in H: m_ij odd}, O=sum_{ij notin H} m_ij, X=sum_{i<j} m_ij, F=number of actual triangles with three distinct classes, T=total number of actual triangles, E=sum_{ij in H} m_ij, D=2T-E, A=sum_i(a_i mod 3).

Then all four exact inequalities hold:
- g F >= (g-2) R;
- g O >= 2(g-3) R;
- g D >= (g-4) R;
- g (X-2A) >= 3(g-2) R.

If H is a single k-cycle and each cycle pair has odd m_ij, then F>=k-2, O>=2(k-3), D>=k-4, X>=3(k-2)+2A. The first three are simultaneously sharp on actual C4-free graphs.

Proof: Retain only actual triangles with three distinct labels. Triangles with two labels contribute two copies of their cross pair and do not affect parity, so every off-template pair still has an even number of retained occurrences. Pair its occurrences arbitrarily. Regard the retained triangles as nodes of a multigraph, each paired side creating a multiedge; no pairing is a loop, as a retained triangle has distinct labels. For a connected component with f nodes and p paired sides, the unpaired sides are precisely template sides, of total count b=3f-2p. Connectedness gives p>=f-1. The odd support of the unpaired sides has even degree at every class, since each retained triangle contributes degree two at each of its three labels, and deleting a paired side twice preserves parity. If the support has r>0 edges, it contains a cycle in H, hence r>=g, and r<=b. Consequently r<=f+2 and r<=p+3. Its template deficit is 2f-b=2p-f>=f-2>=r-4. In every component the deficit is nonnegative because H is triangle-free. Thus g f >= (g-2)r, g p >= (g-3)r, g(2f-b)>=(g-4)r. Across components the symmetric difference of odd supports is exactly the global odd support; hence the sum of their cardinalities is >=R. Sum the inequalities over nonzero supports. The actual off-template count is at least twice the number of paired sides. The total actual template deficit D includes the retained components' deficits and nonnegative deficits from repeated-label triangles. This proves the first three inequalities. For the last, write a_i=3u_i+v_i, where u_i counts all-one-label triangles and v_i counts two-label triangles whose repeated label is i. Then v_i>=a_i mod 3 and X=3F+2 sum v_i. Combine. If H has no cycles, R=0 (an even-degree subgraph of a forest is empty).

The previous directed template mass bound sum_{ij} H_ij M_ij <= 2/3 T_c (T_c=6T, M_ij=m_ij for i!=j) can now be sharpened to <=2/3 T_c - 2(g-4)R/g. The summed transport test, which multiplies this mass by 2, therefore has an additional RHS debit 4(g-4)R/g. This feeds directly into the previous projection/row-consistency bound, with the same centered norms; it is finite, not claimed to remain positive after normalization at fixed class count.

## Strict fractional-versus-integer separations

For each k>=5, choose cycle cross counts 1 on each of k pairs, and one doubled chord 02 of count 2. Put a_i=2 for every class except a_0=3. Every class incidence degree is even and total edge count is 3k+3, divisible by three. There is an exact fractional class-triangle allocation: for each cross pair of mass m assign m/4 triangles of type iij and m/4 of type ijj. The internal use at each class is at most 1; fill unused internal mass with monochromatic triangles of mass (a_i-use_i)/3. Thus all prior necessary fractional triangle allocation inequalities hold. Nevertheless O=2<2(k-3), so no integral class-triangle allocation exists. The quotient is not claimed to meet all actual graph or Ramsey constraints. Classes may be made large enough for ordinary pair capacity if desired.

Sharp actual graph: take k-2 disjoint triangles with label triples (0,i,i+1), 1<=i<=k-2. Boundary cycle counts are one, interior chords twice; F=k-2, O=2(k-3), D=k-4. The graph is 2-regular and C4-free, not a large-order Ramsey witness.

## Additional residue condition and exact integer Hall

For any partition, independently of H, X>=2 sum_i(a_i mod 3). This excludes the two-class quotient a_1=a_2=2, m_12=2, despite its even vertex degrees, total six edges and exact fractional allocation (half a triangle of each two-label type and half a monochromatic triangle in each class). Any integral allocation requires a repeated-label count at each class congruent to 2 mod 3 and therefore >=2; only one two-label triangle is available.

On triangle-free cross support H with even counts, let w_ij=m_ij/2. There is an integral class-triangle allocation iff one can choose integers r_i with 0<=r_i<=a_i, r_i congruent a_i mod 3, sum_i r_i=sum w_ij, and sum_{ij within S} w_ij <= sum_{i in S} r_i for all subsets S. Necessity is the repeated-label count ledger. Sufficiency: route each edge demand w_ij to either endpoint with capacities r_i. The min-cut criterion is exactly the displayed Hall family; total capacity equals total demand, and integral capacities give integral flow. Assign flow to two-label triangles, and (a_i-r_i)/3 to monochromatic triangles. This is a class-allocation characterization, not a graph realizability theorem.

## Evidence

Local exact Python audit: erdos552_cycle_parity_allocation_audit.py, SHA256 e95c038e5a4e6db9e8e9952533288bacb4a8c884d71c2bb7619ea7567ce7de92; JSON SHA256 bfeb4611d73399503a55617f686ea5e31a34b5ccdcaf3421a603e79a6c160ad4. Two executions byte-identical: 138 actual base graphs (113 irregular), 5149 partition ledgers including 37 additional sharp fan graph controls, 2474 even-off ledgers, 263 nonzero parity components, 113 nonzero global odd supports, 37 positive template-debit ledgers, 70 sharp off checks, 71 sharp template checks, 2384 positive residue ledgers, 96 exact fractional-but-integer-impossible quotient profiles. Graph controls overlap earlier audits. Local file attachments, not claimed as remote full blobs. The first and nearest-band positive parity control is atlas-42 N=5 d=2, R=4, O=2; the regular expanded Petersen control N=14 d=3 has R=4, O=2. Positive template debit controls are the disjoint-triangle fans.

Lean source regular/CycleParityAllocation.lean: seven arithmetic/finite-sum auxiliary statements; actual pinned run 49337445517 dispatched; do not claim success before reading compiler receipt. Paired-component construction, flow and transport transfer remain mathematical. Root open; fixed-partition arithmetic improvement need not give universal asymptotic exclusion.

## Supplemental independent separations and controls

The off-template debit is independently stronger than the other three new inequalities: take cycle counts 3, doubled chord 02, and internal counts 3 except a_0=4. All cross degrees are even, total edge count 6k+3 is divisible by three, and the same fractional two-label allocation is feasible (internal use at most 2). The cross budget X=3k+2 >= 3(k-2)+2, and D=k+2>=k-4, but O=2<2(k-3).

More importantly, the template slack debit itself is not implied by the full fractional triangle allocation and the other new aggregate debits. For each k divisible by 3 and k>=9, prescribe cycle pair counts 5, all distance-two chord counts 2, and internal edge count 1 in each class. There is an explicit fractional decomposition: two copies of each consecutive-label triple (i,i+1,i+2) modulo k; these cover each cycle pair four times and each distance-two chord twice. The remaining unit on each cycle pair is allocated as 1/4 of each two-label triangle type, consuming 1/2 of internal edge mass per class. Fill each remaining 1/2 internal mass with 1/6 of a monochromatic triangle. All class degrees are even, total edge count 8k is divisible by 3, and O=2k>=2(k-3), X=7k>=3(k-2)+2k. Yet T=8k/3 and D=2T-5k=k/3<k-4. Thus the previously allowed fully fractional profile is impossible as an integral class-triangle allocation, specifically due to the new template slack constraint.

At k=9: E=45, T=24, O=18, X=63, A=9. The previous template cap is E<=48; the new cap is E<=43. The proposed quotient passes the former and the off-template and combined-residue tests, fails the latter. All quotients are abstract, not claimed actual graph realizations.

The sharp fan ledger is also attained on actual connected regular graphs with mixed original triangle incidence: expand k-2 vertices of a Petersen graph into triangles, for 5<=k<=12, and label these expanded triangles by the fan triples. All remaining original edges are triangle-free. These graphs are 3-regular, C4-free, and give D=k-4 exactly; k=5 yields N=16,d=3,R=5,O=4,F=3,D=1. They are not nearest-band witnesses.

Final expanded audit source SHA256 78ed9fc28b5088f31e52562ebe6824bf8efd8950e890cdf4da7524e49543f189; JSON SHA256 44a73ea22d741e093a80a6e97c6a03eb5e71cd7a79978621457da58ed59d0d27. Both final runs byte-identical. 5157 partition ledgers, 2482 even-off, 271 nonzero parity components, 121 nonzero odd support, 45 positive template debit, 78 sharp off, 79 sharp slack, 8 supplemental mixed regular controls, 96 independent off-debit and 31 independent slack-debit separations. The initial audit hashes above describe the earlier smaller audit, not the final attachment.

The first seven auxiliary declarations passed the actual strict checker, run 49337445517 job 151823036791, archived at verification/g26/cycle-parity-receipt.json (immutable and current Git source bytes match). The second module CycleParitySlack.lean covers the component template slack, girth-scaled global transfer, exact fractional slack separation and combined residue debit; pending the actual checker receipt.
