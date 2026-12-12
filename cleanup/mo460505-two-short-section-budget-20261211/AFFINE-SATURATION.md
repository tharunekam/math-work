# Affine slice rigidity at saturated projection count

Conditional continuation of LARGE-CLASS-CAPACITY.md at ed4ee30fa94f13a381f7914860272dcf80f4e10e, for W102's regular elementary-abelian ternary translation model. Ownership and original geometry remain with W102 and prior contributors. No unrestricted root solve or statement review.

**Theorem.** If q=87 and D=45, the exceptional line of intersection of the two projected planes P,Q consists entirely of neither-labelled charts. The other three neither-labelled charts are outside the hyperplane H=span(P,Q). Of the four other projection classes through the exceptional line, one has its direction line in one of the two remaining planes through that line in H, and three in the other. In the affine complement of H, the three neither-labelled charts project to an affine line in the two-dimensional quotient by the exceptional line's vector space. The singleton direction plane is parallel to this affine line, and its associated affine two-plane is in the slice containing all three neither-labelled charts. The three other special affine two-planes lie in distinct parallel slices of their direction plane.

## Setup

The preceding equality theorem gives 15 distinct projected planes, each with multiplicity three, with P,Q the unique distinct pair meeting in a line J. Each of P,Q contains four neither charts; each of the other thirteen contains exactly one. There are seven neither charts in total. All pure deficits vanish, so a chart has incidence among distinct projection classes equal to 2 if mixed, 3 if neither, and 0 otherwise. Here incidences are among distinct planes, not indexed hosts.

Let H=P+Q (vector dimension four). Each of the thirteen remaining vector three-spaces T meets H in a vector two-space: containment in H would force a line intersection with P and Q, impossible. Choose an affine chart by setting a nonzero linear form with kernel H to one. Each T gives an affine two-plane of nine points, with direction T intersect H. The two exceptional planes are entirely at infinity. In this affine four-space, every point is covered by zero, two or three of the thirteen affine two-planes, with triple coverage exactly the neither charts.

## All four exceptional line points are neither

Write k for the number of neither charts on J. The union of the neither sets on P,Q has 8-k points, so k>=1 and at most k-1 of the seven neither charts lie outside H.

Consider the three affine hyperplane slices parallel to P (here P is a vector three-space in H). Each of the thirteen affine two-planes has direction not contained in P because T intersects P in just a vector line. Hence it intersects each slice in exactly three points. The total incidence count in each slice is 39. Since double-covered points contribute an even number and triple-covered points contribute an odd number, each slice contains an odd number of neither charts. Thus at least three neither charts are outside H. Since k<=4, equality is forced: k=4, exactly three neither charts outside H, one in each slice parallel to P. The same argument with Q gives one in each slice parallel to Q.

Each point of J already has P,Q through it and needs one further distinct plane. No remaining T can meet J in more than one point. There are exactly four special T meeting J, with distinct intersection points; the other nine avoid J. Each of the four special T already uses its unique neither chart at infinity, whereas the other nine each contain exactly one of the three affine neither charts.

## Parallel slice split 1+3

Write J also for its vector two-space, and choose affine coordinates with origin any point in the complement of H. The quotient by J is affine dimension two. The independent linear forms with kernels P and Q give its two coordinates. The three affine neither charts project to three points with both coordinates taking each value of F3 once. Every permutation of F3 is affine (there are six maps x -> ax+b with a nonzero and six permutations). Thus the projected three points form an affine line, not parallel to either coordinate axis.

There are four vector three-spaces through J inside H, namely P,Q and two others C,B. Name C so its image in H/J is parallel to the line of projected neither charts; B is the other. All three neither charts are therefore in one affine hyperplane slice parallel to C and in distinct slices parallel to B.

A special T has direction T intersect H meeting J in a vector line, so this direction lies in a unique vector three-space through J. That space cannot be P or Q, because T meets each in only a vector line. It is C or B. A nonspecial T has direction disjoint from J (vector intersection zero), hence cannot have direction contained in any vector three-space through J.

For two special T with directions contained in the same space C or B, their direction lines at infinity are distinct (the points on J are distinct). Their vector directions span that three-space. If their affine two-planes were in the same slice, they would meet in an affine line (solve the translation difference in the sum of the two direction spaces). This would violate the unique point intersection of the two projective planes. Thus each slice contains at most one of the special affine planes of the corresponding direction.

Let n be the number of special directions in C. For a slice parallel to C containing x of these affine planes, with x=0 or 1, its incidence count is 3(13-n)+9x. Similarly for B with m=4-n and y=0 or 1. Every B slice contains one triple-covered point, so 39-3m+9y is odd, i.e. y=m mod 2. Hence either m=0 (all y=0) or m=3 (all y=1). The case m=0 would force n=4, impossible in three distinct C slices. Therefore m=3 and n=1. In the C slices, the incidence parity equals x since 39-3n=36; the singleton C affine plane lies in the slice with the three neither charts.

In particular the affine triple points are each on three nonspecial planes, giving a partition of the nine nonspecial planes into three triples. This is a necessary structural restriction, not an existence theorem. No claim that the affine triple points themselves are collinear before quotienting.

## Verification

affine-saturation-audit.mjs at 3d1ad215e018ca8572cc36db89e46f5ed311ce70 checks the exact integer slice constraints. The equivalent JavaScript loops were executed before commit and return precisely first=[[4,3,1,1,1]] and second=[[1,[1,0,0],[1,1,1]]], with the C triple slice numbered zero. Geometry is written mathematics requiring independent review; the finite check is not a geometric configuration search.

## Native receipt for preceding LargeClassCapacity module

Native run 48975592857, job 150636191545, succeeded on ed4ee30fa94f13a381f7914860272dcf80f4e10e. Exact source LargeClassCapacity.lean blob 2121de6d82343acb0a88423f66eaf817976017ed. Compiler log reports Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), exit_code 0, source SHA-256 0c3163376dcb80a9b35c56d2469f06ff193670aab6aa071d29756defd8515a59. Actual axiom lines: overlap_budget and q87_saturation_structure use [propext, Classical.choice, Quot.sound]; large_class_pair_bounds, q86_no_saturation, q86_no_quadruple_bound use [propext, Quot.sound]. Artifact 16616724999, 4994 bytes, digest sha256:7173384a33c4301c4ca6847ab4ef7960b64c3542ed10f55a21edcec1c514f397. Logs and artifact metadata checked; artifact ZIP not independently extracted. The five declarations establish arithmetic consequences, not the original geometry or root.
