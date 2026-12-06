# Order fifteen: degree-four exclusion and sparse pivot

Scope: ordinary arbitrary-ground mathematical proof building on the prior order-fifteen cubic exclusion (which used an exhaustive seven-label search). The scalar Lean helpers are candidates, not a kernel proof of the physical statement. Parent ad95a14e1c07ca0d0083db5bf41078e74618ace9.

Claim: each nonsingular order-fifteen square restriction of an oriented simplex boundary has a row or column of degree at most two. Thus the predecessor's order-fourteen determinant ceiling 64 implies the order-fifteen ceiling 128 by Laplace expansion. Neither conclusion establishes integral-basis selection or the unrestricted original.

Use the earlier notation: F has four selected ridges, eight chosen distinct one-external neighbor chambers, c covered outside rows, e outside incidences, and six extra chambers. The predecessor eliminates degrees >=5, cubic nonsingular squares, and c=10,11. We eliminate c=9,8. An outside row has at least one external vertex; a covered row has one and is F-{i,j}+x. Its only one-external cofaces are F-i+x and F-j+x. The eight chosen neighbors each have at least two covered incidences and pass through four distinct selected ridges of F. The covered slot slack is 2c-e <= 2c-16. Each exceptional row must have at least three extra cofaces, since it meets neither F nor the eight neighbors.

## A local two-external coverage observation

Write a two-external exception R=F-I+E, |I|=3, |E|=2. Its three possible two-external cofaces are F-P+E for P a two-subset of I. Each such coface has exactly two one-external ridges F-P+x for x in E. If a coface meets only one exception, both of these ridges must be selected for degree >=3. A two-external coface can meet two distinct two-external exceptions only if their external pairs agree and their omitted triples intersect in two elements. The common coface is then unique.

For two distinct two-external exceptions with six distinct possible two-external cofaces, all six need both one-external ridges if all are selected and there is no further two-external exception. Their required one-external rows form two sets of six: indexed by (P,x) with P a pair in I and x in E. Their overlap has size binom(|I intersect J|,2)*|E intersect H|. It is at most three: if I=J, distinctness gives |E intersect H|<=1; otherwise the pair-intersection factor is at most one and the external-intersection factor at most two. Equality three requires I=J and |E intersect H|=1. Thus at least nine one-external rows are required; if only nine are available, all use omitted indices in the same triple I. Every chosen neighbor must then be F-i+x with i in I, contrary to four distinct selected ridges of F.

If the exceptions share one possible two-external coface, their external pairs agree, I intersect J=P0 has size two, and four noncommon cofaces require eight distinct one-external rows. The common coface needs at least one more, using P0. All nine required rows use only eight possible one-external cofaces: F-i+x with i in I union J (four indices) and x in E (two labels). This endpoint count holds for either choice of the common coface's required one-external ridge.

## c=9: two exceptional rows

Slack <=2. No extra can have >=3 external vertices, as it would need three exceptional ridges. If neither exception has two external vertices, every extra has one external vertex, and all but at most one extra consume at least one covered slot (at most one chamber can contain both exceptions). Hence at most three extras. If exactly one exception has two external vertices, at most three two-external extras are possible and each one-external extra needs at least one covered slot, hence at most five extras.

If both exceptions have two external vertices, each needs all three possible two-external cofaces. If six distinct, the two-external coverage observation contradicts four distinct selected ridges. If five distinct, four noncommon cofaces and the common coface require at least nine covered rows, which exhaust c=9. The eight chosen neighbors must be among the eight possible one-external cofaces of those rows (each has at least two covered incidences), hence are precisely those eight. The sixth extra would have one external vertex and need two covered incidences, but every possible one-external coface of any covered row is already chosen. Contradiction.

## c=8: three exceptional rows

The covered slots are saturated. A one-external extra needs at least two one-external exceptions (at most one ridge of F), and there is at most one such extra for any given pair of exceptions. A two-external extra needs at least one two-external exception and there are at most three two-external cofaces per such exception. An extra with >=3 external vertices must meet all three exceptional rows, and there is at most one such extra (two distinct ridges determine at most one coface). Call this a high extra.

If no exception has two external vertices, there are at most three one-external extras and one high extra. If exactly one exception has two external vertices, at most one one-external, three two-external, and one high extra exist. Both contradict six extras.

If exactly two exceptions have two external vertices, no one-external extra can occur. If the third exception has >=3 external vertices, only the unique possible high extra can meet it, contrary to its minimum degree three. Otherwise the third exception has one external vertex, so no high extra can meet all three. The two two-external exceptions must each have all three possible two-external cofaces, with six distinct cofaces to supply six extras. Their two one-external ridges apiece must be covered or the third exception. There are only nine one-external outside rows in total; apply the two-external coverage observation to contradict the four distinct selected ridges.

Finally suppose all three exceptions have two external vertices. No one-external extra can occur. A high extra would necessarily have exactly three external vertices, and the three exceptions would be obtained by deleting one of those three vertices, so their external pairs are distinct. Each exception would still need at least two two-external cofaces, no such coface shared between different pairs. This requires six two-external extras plus the high extra, impossible.

Without a high extra, all six extras are two-external. Each exception has all three possible cofaces, giving nine incidences. If their external pairs are not all identical, at most one pair of exceptions can share a coface, giving at least eight distinct cofaces. Thus the external pairs are identical. At most one coface is shared by each pair; union size six requires all three pairwise overlaps and no triple overlap (inclusion-exclusion). The six extras consequently consist of three meeting a single exception and three meeting two. They have six distinct omitted pairs P. The first three each require both one-external ridges and the other three each require at least one. All these rows are distinct across omitted pairs, so at least nine covered rows are required, contradicting c=8.

This completes the degree-four exclusion; complementation excludes degree-four rows. The prior cubic result now supplies the order-fifteen sparse pivot. The determinant ceiling 128 is conditional only on the prior order-fourteen ceiling and earlier incidence results, not on any new numerical search.

## Independent finite check

checkCoverage.js independently tests the local two-external coverage observation on up to six omitted indices and four external labels (enough for two triples and two pairs). It also tests the six-coface count for three omitted triples on six indices with common external pair. For the latter, this is a sample cross-check, not the proof for arbitrary nine-index unions; inclusion-exclusion above is the unrestricted argument. The exact runtime output is in CHECK.json. The prior order-fifteen cubic result still has its separate finite-search dependency.

The eight Lean helpers encode scalar bounds only; fresh-import axiom audit is pending.
