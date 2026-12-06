# Global dichotomy for rank-one quotient hosts

Continue QUOTIENT-HOST-RANKS.md at a2b7f5935cb992e945d74d4d43224ec2060ca9cc. Hypotheses are the regular F3^7 translation model (2187,3,27) with linear automorphism g of Jordan type (3,3,1). The following restrictions apply to all three fixed quadrangle types, not merely Q disjoint from A. No constructive interval is reassigned.

Write K=im(g-I)=A+J (coordinates (a,j)), A=H intersect K and pi(a,z,j,t)=(z,t). Identify A and J via the injection used by g(a,j)=(a+j,j) on K. A rank-one host other than H has two-dimensional kernel W in K, cannot lie in E, and has exterior projective quotient image p=(z,t), t!=0. Its intersection with A has dimension at most one; if nonzero, that direction must be short, since the host also meets H there.

## Kernel classification

There are three types.
* G: W intersects A trivially, hence is a graph a=M j. Its three g-images have kernels M+lambda I (lambda in F3), and the host is not fixed.
* S: W intersects A in a short direction s and is not g-invariant. It has form span{(s,0),(a,j)} with nonzero j, whose projective direction l=[j] is different from [s]. Its g-images replace a by a+lambda j. These three distinct kernels contain every one of the nine nonshort projective points over l in K, exactly once: with j normalized, the three affine lines a+lambda j+F3 s partition A.
* F: W intersects A in s and is g-invariant. It has the same form with [j]=[s], as invariance is equivalent to (j,0) belonging to W. Such a host must itself be fixed: a distinct g-image with the same W would share a two-dimensional subspace. Conversely a fixed host has a g-invariant kernel. By CHART-NORMAL-FORM.md, for every fixed short s in A the number of fixed hosts in the chart t=[s] is zero or three, and all their kernel projections are [s]. If three exist their kernels must be the three different choices of a modulo F3 s. They again partition the nine nonshort points over l=[s] in K.

For a type-S host orbit with kernel projection l, its exterior chart t cannot be l. To see this, normalize j=t when [j]=[t] and choose an affine fiber plane parametrized by (a_b+alpha*s+beta*a,j_b+beta*t). Its g-image has parametrization (a_b-a+j_b-t+alpha*s+beta'*(a+t), j_b+beta'*t). Equality with a point of the original plane is equivalent to (j_b-a-t)+beta'*t belonging to F3 s. Since t is not parallel to s, there is exactly one beta' solving this in A/F3 s, and hence three common affine points. But the two hosts also share s, contradiction. When t is not l, the projected j-lines of the three affine planes are disjoint, so this particular within-orbit intersection obstruction disappears.

## Global exclusion of mixed G and S/F types

A graph kernel intersects any one of the four J-fibers in K at one nonshort direction, because it is disjoint from A. Every type-S orbit consumes an entire J-fiber by its three kernels. Likewise any three fixed type-F hosts consume an entire J-fiber. All nonshort directions belong to unique vector hosts. Thus if even one type-G orbit occurs, no type-S orbit and no fixed host outside H can occur anywhere in the geometry, regardless of their exterior quotient images.

Conversely if no G occurs, each S orbit and each block of three F hosts consumes a different J-fiber. There are only four J directions. This is a global obstruction proved directly by the kernel partition, not a finite cap search.

## Consequences for quotient-rank counts

Let u be the number of G orbits in the graph branch, or the number of S/F blocks in the nongraph branch. The rank-one total is n1=1+3u. In the graph branch 1<=u<=3 (four kernel nonshort points per graph, all disjoint); in the nongraph branch 0<=u<=4, and the q=0 case forces u=0. The previous quotient identities give

    (n1,n2,n3)=(1+3u,36-12u+3W_A,72+9u-3W_A),
    W_A=0 mod 3.

A rank-two host has just one projective kernel point in K. There are 36 nonshort points of K outside A. In the graph branch, precisely 36-12u rank-two hosts have a nonshort kernel and 3W_A have a short kernel. In the nongraph branch the corresponding counts are 36-9u and 3(W_A-u). In particular W_A>=u in the nongraph branch. If u=4, every rank-two host has a short kernel and W_A>=6 by divisibility. No assertion about full geometry follows from these counts.

The rank-one exterior G orbits have distinct quotient points for every Q, not just Q disjoint from A. Indeed the previous collision census used only disjoint graph kernels, four shorts per host, and the affine collinearity of forced intersections. These remain true when A contains shorts: the graph kernels contain none. Thus the graph branch has u distinguished different chart-height layers, each containing at least three exterior orbit labels.

## Independent physical replay and local pair frontier

An independently generated physical-subspace census at f2bded3c53821a9124070ae20cb0e917d3639b75 (verify-quotient-host-orbits-physical.mjs, blob d0171d72f76089a1bf6ea6e857d8f7d2c05ef619) constructs the 130 two-dimensional subspaces of F3^4 directly as spans of pairs of projective points. It forms all nine affine cosets of each permitted kernel, takes g-orbits by acting on their nine explicit points, and tests within-orbit and pair intersections. It does not use the trace-zero graph representative construction or the matrix-intercept action of the first verifier. The two implementations agree on all 6,561 kernel-compatible G-G pairs for each t: 2,187 host short-count failures and 4,374 cap failures. The physical implementation also rejects 22,842 incompatible kernel pairs per t and finds no G-G survivor for any q.

For q=1 (respectively q=2) choose the short directions of A to be one (respectively both) coordinate axes, which is without loss for the kernel/quotient tests: GL(2,3) acts transitively on ordered distinct projective directions and can be applied simultaneously to A,J,T. The following table is per exterior quotient point (z,t). The local enumeration omits z because g and the affine intersection tests do not depend on z.

| q | t in Q intersect A? | G orbits | S orbits | F single hosts | S-S necessary-condition survivors |
|---|---|---:|---:|---:|---:|
|0|no|243|0|0|0|
|1|yes|243|27|9|81|
|1|no|243|18|0|18|
|2|yes|243|45|9|261|
|2|no|243|36|0|36|

The S counts also follow from the kernel classification: for each short s, choose l different from s and t, and one of nine cosets of a representative kernel, with l fixed. In all nonzero-q rows every local G-S pair is rejected by an illegal intersection. G-F pairs can individually pass (1,458 of 2,187 in each chart with F singletons), but cannot coexist globally with the required block of three fixed hosts, as proved above. S-S survivors satisfy only kernel/affine intersection, at-most-four forced shorts per host, and no collinear forced shorts with each other or with the fixed shorts of A. They do not assert local short-set completion, simultaneous host assignment or a full geometry.

Both sources were executed to completion in JavaScript and read back byte-for-byte. No Lean verdict or root proof is asserted. The next exact host test is to combine the nongraph branch's disjoint J-fiber block assignment and the graph branch's distinct exterior layers with the full short-cap search and rank-two quotient-image lines.
