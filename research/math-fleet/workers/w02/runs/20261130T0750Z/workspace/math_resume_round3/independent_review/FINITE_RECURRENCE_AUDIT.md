# Independent review of the finite minimum-cover recurrence

**Verdict.** The argument establishes the stated finite identity on paper for every integer base chromatic number \(q\ge 2\). I found no mathematical error or specific Lean proof failure in the 22 new theorems on source inspection. All 22 named guards have the intended types. The new code has no compiler or axiom report in the reviewed evidence. The archived run checked the two complete prefixes on an earlier revision.

## Identity and evidence

I compared the bytes of both assembled files with the owner archive for run 46364122039 and independently reconstructed each file from its prefix and three components with two LF separator bytes. Both reconstructions matched exactly.

| Input | Bytes | SHA-256 |
|---|---:|---|
| Archived source prefix | 26,499 | d2f938656c0f4f355a9ca512c64949e9e5011037b76790ee746f0d485e288282 |
| Complete source | 43,386 | 07bbf17545bf6eae331db72729ef3ce0ebe75c16ae4909811fd9f7d85a54af21 |
| Archived guard prefix | 9,400 | a2f7bf755d6889cb1c15256019e3014af0b0383d2e58659a3976cf5115f54484 |
| Complete guard | 19,302 | 1fba69f1f67f4fc23b11477a1445cbd0477d64029898c014b78e62963b357ae7 |

The appended source and guard suffixes, including separators, are 16,887 and 9,902 bytes. Their hashes are c3ae24ad1a61e0e40c860e73c4fb9e7f6a55587bc295d3eda9c7ac339b0c73ac and 9e1f2d7b6b99b6d4b195bd86d0bfd5e39c813a7865b12c3fd7a3ed3602b6f5c5. In the preflight, new_recurrence_tail identifies the final seven-theorem component. The two hashes in the assignment identify the complete assembled files.

Each assembly has 19 archived and 22 appended named theorems. I matched every appended name and its order to the verifier request, checked that each named guard calls its corresponding root-qualified declaration, and read the guard types and four definitions. The source imports are limited to the original three mathlib modules. None of the six component files contains a proof placeholder, extra axiom, unsafe declaration, or options override. The archived result records a successful compiler invocation on its full assembled source and four separately printed theorem/guard pairs from its last increment. The new preflight has zero axiom reports.

## Mathematical review

Write \(h(q)\) for the least order of a finite triangle-free graph with chromatic number exactly \(q\). For each exact-\(q\) base \(F\), a family of independent sets qualifies when, **for every** proper \(q\)-coloring and every excluded palette color \(a\), **some one** family member contains vertices of **all** other colors. The family member can depend on the coloring and \(a\). Both statements and guards use this quantifier order. The sets may overlap or leave vertices uncovered. A witnessing member may also contain a vertex colored \(a\). The minimum family size is \(\tau(F,q)\).

| Assembled source | Argument checked |
|---|---|
| 775–832 | If no neighborhood sees all colors other than \(a\), pick a missing alternative color separately for each vertex. Recolor only the vertices originally colored \(a\). Their color class is independent and the replacement avoids every unchanged neighbor's color. The resulting proper coloring omits \(a\), contradicting surjectivity for an optimal palette. The reasoning respects empty palettes and single-color palettes. The extension theorem separately requires positivity. |
| 835–906 | Full neighborhoods are independent in a triangle-free graph. Relabeling by vertex cardinality gives a finite family. Natural-number minimum membership produces an attained optimum. Every occurrence requiring a minimum witness carries the requisite nonemptiness evidence. |
| 916–972 | To push a family from \(F\) to an isomorphic graph \(H\), pull the new coloring back to \(F\), then push its vertex witnesses forward. Independent sets transport in the same direction. The reverse neighborhood family is independent because the reconstructed graph is triangle-free. Its cover property follows from noncolorability of the whole graph in the specified palette. |
| 975–1005 | Extending an attained cover makes a triangle-free graph of the next exact chromatic number. Its order is the base order plus the family size plus one apex. Relabeling to a standard finite vertex type preserves both graph properties. |
| 1015–1076 | The same quantified witness \(F\) supplies both summands of the cost. Nonemptiness at all positive chromatic numbers follows by induction from a one-vertex edgeless graph using full-neighborhood extension. Relabeling an attained family supplies the required upper bound on the relabeled cover cost. |
| 1079–1087 | An attained minimum-cost base yields the upper bound on the next minimum order. Only the positivity of \(q=k+1\) is needed for this inequality, so it includes \(q=1\). |
| 1090–1129 | Choose a graph attaining the order minimum. Its exact chromatic number and the trivial coloring by vertices guarantee an available apex. The checked criticality theorem gives exact chromatic number \(q\) for the graph outside the closed neighborhood. The apex neighbors supply a feasible independent family, so their count bounds the base's cover cost. The order partition into base, neighbors, and apex yields the reverse inequality. Antisymmetry gives the identity. |

The order minimum ranges over standard finite vertex types. The source expresses the successor on extended naturals. Casting the natural successor gives the catalog's chromatic-number condition. The catalog definition in the pinned 1013.lean is consistent with this identification. The complete source has no catalog import or theorem stated with Erdos1013.h3. The finite identity gives no asymptotic bound by itself. Such an argument requires control of the excess base order plus the cover cost for the same base at every sufficiently large \(q\).

## Endpoints and independent finite checks

- At \(q=1\) a proper coloring and its only excluded color still require a family index. Every nonempty edgeless base therefore has \(\tau=1\). The minimum cost is 2 and the proposed right side is 3. The edge graph gives \(h(2)=2\). This rules out removing the positivity hypothesis on the source's \(k=q-1\).
- At \(q=2\) the edge graph has \(\tau=2\), since a single independent set cannot hit both colors in the edge's two-coloring. Two singletons suffice. Every larger exact-2 base has order at least 3 and needs at least one set. Hence the minimum cost is 4. The shortest odd cycle in a triangle-free nonbipartite graph has length at least 5, and the five-cycle attains this. Both sides are 5.
- At \(q=0\), outside the theorem's range, the empty graph has chromatic number zero and has an empty cover because there is no excluded color. Both sides would equal 1 in this isolated case.
- The independent script check_small_models.py enumerates all proper colorings and all families of maximal independent sets. Maximal sets suffice because enlarging any member preserves every positive hit requirement. On the five-cycle, every apex gives a two-vertex base with \(\tau=2\) and total cost 4. On the eleven-vertex full-neighborhood extension of the five-cycle, the five originals give \((|F|,\tau)=(6,4)\), the five clones give \((7,3)\), and the apex gives \((5,5)\). All eleven bases have chromatic number 3 and total cost 10. The script also checks triangle-freeness and chromatic numbers 2, 3, and 4 on the three constructed graphs. These witness checks do not establish the global minimum at chromatic number 4.

## Lean API and guard review

- The pinned Vertex.lean defines the coloring constructor at lines 92–95, coloring composition at 130–133, trivial finite coloring at 288–289, chromatic bounds at 332–356, the surjectivity equivalence at 445–447, the one-vertex base case at 449–451, and isomorphism congruence at 641. The hypotheses, equality orientations, and palettes match the applications.
- Combinatorics_SimpleGraph_Maps.lean supplies adjacency transport at 337–338, exhibits RelIso.symm_apply_apply at 653–656, and defines overFin and overFinIso at 819–824. Combinatorics_SimpleGraph_Copy.lean gives forward containment for an isomorphism at 421. Combinatorics_SimpleGraph_Clique.lean gives backward transport of clique-freeness at 448 and neighborhood independence at 879. These give the directions used in both cost inequalities.
- The reverse inequality uses the same local finite instances in the cardinal decomposition, the relabeled base bound, and the neighbor cover bound. The terminal natural arithmetic is \(C\le n+t,\ t\le d,\ M=n+d+1\), which implies \(1+C\le M\). The cast rewrite at line 1106, typed minimum eliminations, and exact agreement of the arithmetic expressions seen by omega still require Lean elaboration. I found no mismatched instance, cast direction, or unavailable named API in those applications.
- The four reflexive examples at guard lines 247, 254, 259, and 391 check Covers, coverSizes, tau, and baseCosts. The final guard at 431–438 spells out both infima and repeats the base witness in its cover summand. This guards the joint minimum against a change to separate minima, a minimum-order base alone, or a different palette.

**Presentation defect.** The immutable prefix at lines 19–20 describes the original helpers as stopping before the minimum-cover recurrence. Read as an introduction to the new complete file, this is out of date. Lines 1126–1129 supply the finite recurrence on the stated domain. An appended section status or release note can scope the original header while preserving the prefix's verified bytes.

**Verification status.** The independent Python checks passed. No Lean executable was available for this review, and I made no source edit or remote change. An owner kernel result for the exact complete source and guard hashes remains the outstanding formal verification evidence for this snapshot.
