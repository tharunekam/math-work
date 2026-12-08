# Online twin extraction from the squarefree third-collision budget

Erdős 41, w48. This strengthens the pair-collision structural analysis in PairFreePrimitiveThirdMoment.md, but does NOT remove the repeated-summand obstruction to the original root. Written proof, not a Lean verdict.

## 1. Definitions and local witnesses

For a finite set A of distinct integers, let P4 be the collection of four-element sets supporting an equality between two disjoint pairs, and P3 the collection of three-term AP supports. Each four-set has at most one unordered pair equality: in increasing order a<b<c<d it must be a+d=b+c. Write C6(A) for the number of unordered equalities between two disjoint three-element subsets (all six sites distinct); count equalities, not necessarily distinct six-site unions.

For any prescribed three distinct sites the number of P4 supports containing them is at most three: each of the three ways of choosing the known site paired with the missing site determines that missing site. For a pair P define its codegree as the number of P4 supports containing P.

Let B(A) count unordered pairs of distinct P4 supports intersecting in exactly one site x. Then
    B(A) <= 9 C6(A).
Orient the two pair equalities as x+a=b+c and x+d=e+f. Subtracting gives a+e+f=d+b+c, with all six sites distinct. For a fixed unordered triple equality, fix an orientation of its sides L,R. Choose a in L and d in R (nine possibilities); e,f=L minus a and b,c=R minus d. Recover x=b+c-a and thus both original supports. Swapping the original supports allows this fixed orientation; no factor depending on |A| is needed. This injection with bounded fibres uses exact integer equations, not an estimate of approximate energies.

## 2. High-codegree pairs, general finite stability

Call a pair high if its P4 codegree is at least 10. Choose any maximal matching M of the high-pair graph, leaving unmatched vertices U. Call a P4 support split if it contains exactly one endpoint of some pair in M. For every split support E choose one such pair {x,y}, with x in E and y not in E. Among the at least ten supports F containing {x,y}, at most 3*3=9 contain any of the other three sites of E, by the three-fixed-sites bound. Hence F intersects E exactly in x. Every unordered singleton-intersection pair can witness at most two split supports (its own members), so the number of split supports is <=2 B(A).

A nonsplit support either consists of two full matched blocks, or contains an unmatched site x. Fix one nonsplit support E_x containing each such x, if it exists. Every other nonsplit support F through x either shares a second site y of E_x or intersects E_x exactly in x. If y is unmatched then codegree(x,y)<=9 by maximality. If y is matched then F must also contain its mate, and the three-fixed-sites bound gives at most three choices. Thus at most 27 nonsplit supports through x share a second site (including E_x). The singleton-intersection incidences (x,F) map injectively to the unordered bad pairs (E_x,F), because x is their unique common vertex and E_x is fixed. Summing over unmatched x gives at most 27|A|+B(A) nonsplit supports that contain any unmatched site.

Consequently, apart from at most 27|A|+3B(A) <=27|A|+27 C6(A) exceptions, every four-site pair collision is the union of two matched pairs. For a matched pair P={u<v}, define s(P)=u+v, d(P)=v-u. Two disjoint matched pairs support a pair collision exactly when their sums or their positive differences agree. These alternatives are exclusive: the pair is determined by its two labels, so disjoint pairs cannot have both labels equal. Hence the number of ordinary P4 supports differs from
    sum_s binom(number of blocks of sum s,2)
    + sum_d binom(number of blocks of gap d,2)
by a nonnegative error <=27|A|+27 C6(A). This holds for arbitrary finite integer rows, even with repeated triple collisions or many pair collisions, with no height assumptions.

If C6=0 then no support splits a high pair, and two high pairs cannot share a vertex (choose a support containing one but avoiding the other endpoint of the other pair, using the same three-fixed-sites bound). In that case the high pairs themselves are a matching. These pairs can be computed without a matching choice.

There is a further mixed-label estimate for ANY matching of distinct-site pairs in ANY integer row. For each block P let s_P be the size of its equal-sum class and d_P the size of its equal-gap class. The quantity sum_P (s_P-1)(d_P-1) counts triples of distinct blocks P,Q,R with s(P)=s(Q) and d(P)=d(R). Write P={p<q}, Q={r,s}, R={u<v}. Then
    q+q+u = r+s+v.
The supports are disjoint; this is a five-distinct-site collision with one repeated summand. Given such an unordered triple equality, orient it with its repeated term on the left. The repeated q and singleton u are determined; there are at most three choices of v from the right, then Q is the other pair and p=q-(v-u). Thus if C5r counts disjoint unordered equalities of the pattern (2,1) versus (1,1,1), mixed-label incidence is <=3 C5r. In terms of ordered disjoint words W3 from LinearCollisionDensity.md, it is <=W3/12, since each C5r equality contributes 36 ordered presentations. In particular on a B3-plus row every nontrivial sum-class of matched pairs is disjoint from every nontrivial gap-class. All but O(n) four-site pair collisions are therefore disjoint classes of parallel or equal-sum pairs, rather than arbitrary overlapping families. On a near-plus row the mixed incidence itself is bounded by the genuine primitive third-collision count.

## 3. The online version and a single prefix-uniform thinning

Let a_1<a_2<... be a finite or infinite row. At each rank n compute the newly high pairs using only the first n sites, in a deterministic order, and add each to a permanent matching if neither endpoint has yet been matched. The codegrees are nondecreasing. At each cutoff n, the selected matching M_n is maximal in the high-pair graph of that prefix: every high pair either was selected or was rejected because a permanent selected pair already met it. Every chosen pair has its ten witnesses inside that prefix, even if a later cutoff discovers many new high pairs.

In the full union matching retain the earlier site of each pair and every uncovered singleton. This defines one subrow T (not a selection that changes with the cutoff). At least ceil(n/2) of every prefix survive, because a pair meeting an initial prefix contains its earlier member in that prefix. Future matching decisions cannot invalidate this quota. At each cutoff the surviving sites avoid containing both endpoints of ANY pair in M_n; future decisions only remove further sites.

Let P4_T(n) count four-site pair collisions in T within the original prefix of length n, and write B_n=B(A_n), C6_n=C6(A_n). Supports surviving in T that touch M_n must split a pair of M_n, so there are at most 2B_n of them. For supports avoiding M_n, use the fixed E_x incidence argument solely on these supports, all of whose vertices are unmatched. Each such support is counted four times, once for each x. Hence
    4 P4_T(n) <= 27 n + 9 B_n <= 27 n + 81 C6_n.

For APs in the surviving prefix, let t_x count the distinct pairs {u,v} with u<v and u+v=2x, x in the surviving prefix. Distinct such pairs are disjoint; their unordered pairings produce P4 supports, and those supports for different midpoint x are distinct (unique pair equality). Thus sum_x binom(t_x,2)<=P4_T(n). The elementary inequality t<=1+binom(t,2) for all nonnegative integers yields
    P3_T(n) <= |T intersect [1,n]_ranks|+P4_T(n).
The number of primitive pair supports plus six-distinct triple supports in T up to the original rank n is at most
    n + 2 P4_T(n) + C6_n <= 15 n + 42 C6_n.
No assumption about the number of repeated-summand triple equalities was used.

## 4. Consequence for the all-scale collision approach

If one bounded-cubic increasing infinite integer row has limsup C6(A_n)/n<=C<infinity, the single online thinning T retains at least half of each prefix. Its jth original rank is <=2j. On its own first j sites the combined number of primitive pair supports and six-distinct triple supports is consequently <=(30+84C+o(1))j. These supports have bounded one-missing-site completions by the linear equation argument in LinearCollisionDensity.md. Applying that already proved ordered random deletion theorem to JUST this combined family gives one subrow with positive lower rank density in T avoiding all those collisions. Hence it is Sidon and has no six-distinct triple collision (a B3-star row in the usual terminology). The resulting row remains bounded cubic, with a finite enlarged constant. Conversely any bounded-cubic Sidon B3-star row has C6=0. Thus the existence of a bounded-cubic row with linear six-distinct collision cost is EXACTLY equivalent to existence of a bounded-cubic Sidon B3-star row; no separate primitive pair budget is required even here.

This is NOT yet equivalent to an ordinary B3 counterexample. A Sidon B3-star row has injective squarefree triple sums (shared-site collisions cancel to Sidon), but it can have disjoint triple collisions with repetitions, particularly C5r and the (2,1) versus (2,1) pattern. The previous B3-plus reduction required eliminating those as well. No proof here asserts positive-density extraction from Sidon B3-star to B3, or superlinear C6 in every bounded-cubic row. It does isolate the remaining repeat-only obstruction without paying pair-energy costs. No upstream root filing; no kernel claim.

The companion exact regression enumerates pair supports, disjoint squarefree equalities, singleton incidence witnesses, matched label classes, five-site repeated collisions and all prefixes of each tested online matching. It checks the stability inequalities and the permanent earlier-endpoint quotas independently of any asymptotic extraction.
