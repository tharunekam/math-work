# Rank-six star roster with a weight-12 anchor inside the support hyperplane

## Exact scope

Use the hypotheses of [Q428-SIGNED-SUPPORT-RANK.md](Q428-SIGNED-SUPPORT-RANK.md): the conditional regular ternary translation host layer, with anchor p of weight 12, nonanchor histogram (h1,h2,h3,h4)=(9,1,23,4), four weight-four points A, nine weight-one points L, unique weight-two point y, and 23 weight-three points T. The signed support U=span(A,L,y) has dimension six; all-positive support quadrangles intersect pairwise, and a support quadrangle containing y is disjoint from every all-positive one. Here assume p lies in U, the case not addressed by [Q428-RANK6-STAR-CENSUS.md](Q428-RANK6-STAR-CENSUS.md).

**New result.** The six A-pair hosts have the same star roster as in the anchor-outside case. Each has precisely two A points; the three pure hosts contain two L each and their A pairs form a star; the three mixed hosts each contain one L and one T. The six hosts all lie in U. For a fixed normalized star roster, 91,840 signed support codes yield 1,792 cap and mandatory A-secant compatible codes. All have exactly six possible anchor positions before adding the three T completions. After adding those completions, exactly 1,536 (code, mixed completion, anchor) triples remain (768 distinct codes); every surviving mixed completion has a unique anchor. For each of the 1,536 triples there are exactly nine individually eligible further T positions. Their simultaneous cap and A-secant compatibility permits at most five further T points. In fact there are at most seven T points total in U, by the neighbor count below. These are necessary conditions, not geometries.

## 1. Roster reduction independent of anchor placement

Every A point has twelve residual hosts and 36 distinct residual neighbors, precisely every other positive nonanchor point. Every L has three residual hosts and must meet all four A, so at least one of its hosts contains two or more A. The six A-pairs occur once each. A host with three A consumes three pairs and has room for at most one L; the remaining three pairs can account for at most six more L slots, fewer than the nine required. Four A in a host is even more restrictive. Therefore there are exactly six pair hosts each containing exactly two A.

All nine L occur in these six hosts, so at least five pair hosts contain an L and lie in U. Suppose one of the six has no L. The other five have ten non-A slots; either all ten are L (exactly one repeated L) or nine are L (all distinct) and one slot is not L. In the first case all five hosts are pure, with two complementary pairs among their A-pairs. Those complementary pure hosts must intersect, requiring two distinct repeated L, impossible. In the second case four hosts are pure, and four edges of K4 must include a complementary pair. Those pure hosts would require a repeated L, impossible. Thus all six contain L and all lie in U.

Now the roster argument in Section 1 of Q428-RANK6-STAR-CENSUS.md applies without p outside U. If s complementary pairs are joined, their twelve non-A slots contain 12-s distinct points, exactly nine of which are L. There must be a non-L point on each disjoint complementary pair, since pure hosts intersect. Hence each such pair has exactly one non-L slot, none is shared, and no joined pair has a non-L slot. A mixed host with y instead of T would intersect a pure host from another complementary group at an A, contrary to the signed-support rank-six theorem. This gives the same 27 patterns. The earlier code, cap and host-span tests did not use p outside U; they reject all but the four star patterns. The four are equivalent under relabeling A and L, so it suffices to enumerate one, namely state 111, with pure A-pairs 01,02,03.

## 2. Anchor position and extra marks

The quotient theorem in [WEIGHT12-QUOTIENT-TANGENTS.md](WEIGHT12-QUOTIENT-TANGENTS.md) shows that every projected residual host meets the anchor-line union only in its four marks and a residual secant cannot contain any third marked point. Therefore for all distinct positive nonanchor marks a,b,c with a in A, the anchor p cannot lie in span(a,b,c): the projected triple would be dependent, contradicting the used residual pair ab. Projection is injective on all marks by the cap condition with p. This applies to the fourteen support marks, to the three mixed T completions, and to any further positive marks.

All mandatory A-pair secant endpoints outside the six known hosts must be distinct from the known host spans and from endpoints of other such pairs. This remains true even if there are additional contained hosts in U. Two secants through the same A can intersect only at that A, by the cap property. Two secants through distinct A cannot occur in the same additional host, because every A-pair already occurs in one of the six known hosts. Distinct hosts cannot share a nonshort endpoint. These arguments justify reusing the earlier A-secant filter without the assumption that U has exactly six hosts.

The replay constructs the exact same signed support codes as the pinned independent JavaScript census (commit 1a5d47ad06591e0ea7e2efec0a49e147a641e7e6, blob 1306f6a65b0308e3b97495dbaf74f8d0f96032f7). It first computes the union of all spans of support triples containing A and takes its complement among the 364 projective positions in U. A second implementation explicitly projects each of the 364 potential anchors by eliminating a pivot coordinate, checks distinct nonzero projected marks, and checks every projected A-secant for a third mark. The two predicates agree for every position in every one of the 1,792 support codes. The same independent projection predicate checks every anchor after all mixed completions and every individually tested extra mark.

For the mixed completion, each host has four possible fourth marks, obtained by signed sums of its three known independent marks. Every compatible triple of completions is checked; there are 5,120 before the anchor condition. Exactly 1,536 admit an anchor, and each admits just one. The count of codes admitting at least one anchored completion is 768.

For each anchored completion the replay exhausts all 364 projective points for a further T mark: preserve the cap, avoid every known host and mandatory A-secant endpoint, avoid the projected A-triple obstruction and preserve distinct mandatory A-secant endpoints. Each has exactly nine individually admissible further marks. Enumerate every subset of those nine, enforce pairwise cap, quotient and A-secant compatibility, then the full cap condition. The exact subset size profiles are:

| Subset size | type I | type II |
|---:|---:|---:|
|0|1|1|
|1|9|9|
|2|24|26|
|3|20|31|
|4|5|18|
|5|0|4|
|6–9|0|0|

Each type occurs on exactly 768 anchored completions. Hence the number t of T points in U is at most 3+5=8.

## 3. Tightening t to seven

The weight of U is 12+27+3t, so it contains a=5+t hosts by the hyperplane identity. For each A point, all 13+t other positive marks in U are residual neighbors; a contained residual host gives three neighbors in U, and a noncontained host gives at most one. If a_q is its contained residual host count, then 13+t <= 12+2a_q, i.e. a_q>=ceil((t+1)/2). Three of these hosts for each A are already the six pair hosts, and each additional host can contain at most one A. Thus a>=6+4 max(0,ceil((t+1)/2)-3). At t=8 this forces a>=14 although a=13. Consequently t<=7. If t=6 or 7 there must be at least four additional residual hosts in U; if t=6, at most one anchor host lies in U, and if t=7, at most two.

## Verification and current limitations

Executable source [verify-q428-anchor-inside.js](verify-q428-anchor-inside.js) at 2e052a0d1a57f82015784919233791a2bbd6c8f2, blob 0508d2947dec820c39153294dcf1714cf8c93a6a, was executed successfully and read back byte-for-byte. Run with Node.js. The exhaustive code generator is inherited from the previously independently checked hyperbolic line-splitting enumeration; the new quotient obstruction has two distinct exact predicates. The new candidate-subset count is an exhaustive nine-bit mask enumeration, not a classification of physical geometry. A second independent subset enumerator and a complete constrained contained-host extension census remain desirable.

Central generation 15 was observed expired, and existing guarded renewal 47718706763 still queued. Constructive successor 47651743814 had two completed waves with the third queued; the original census 47505631486 was completed successfully. No competing lease request, signed range reservation or change to another worker's scope is made. The official status/desk endpoint remained inaccessible. This note only restricts one equality histogram; no complete root proof, new Lean acceptance, upstream submission or merge is claimed.
