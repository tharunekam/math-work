# No group of order 27 containing an element of order nine

Conditional theorem for the regular F_3^7 translation model with parameters (2187,3,27). Together with NO-EXPONENT-THREE-27.md and GLOBAL-GROUP-BOUND.md, this improves the full linear automorphism group bound to nine. The registered existence theorem remains open.

## Complete normalizer parameterization

Suppose G has order 27 and contains T of order nine. Every element of the linear 3-group is unipotent, with order dividing nine since the dimension is seven. The earlier square-zero exclusion implies T has one Jordan block of size seven: if N=T-I had N^6=0, then the nonidentity order-three element T^3=I+N^3 would have square-zero difference. Identify V with R=F_3[t]/(t^7), with T multiplication by 1+t. Its cube fixes H=(t^4,t^5,t^6) pointwise. The common-fixed-line exclusion implies every nonidentity order-three element of G has exactly this fixed space.

The subgroup <T> has index three, hence is normal. For an element S outside <T>, conjugation on T has exponent r in {1,4,7}, since the action has order dividing three in Aut(C9). We can arrange S^3=1: its original cube is T^(3c), and replacing S by T^j S replaces its cube by T^(3c+j(1+r+r^2))=T^(3c+3j). Choose j=-c modulo three. If r=7, replace this new S by its inverse to get r=4. Thus it suffices to consider r=1 or 4 and an order-three S outside <T>.

The conjugation equation is S N S^-1=(1+N)^r-I. Therefore S on R is uniquely of the form
S(p(t))=f(t) p((1+t)^r-1) modulo t^7,
where f=S(1) is a unit. Its constant coefficient is 1, because the order-three linear map acts trivially on the one-dimensional quotient R/(t). There are exactly 3^6=729 possibilities for each r. This is an exhaustive normal form, not a sample of embeddings. The putative group comprises precisely the 27 matrices T^j S^k for 0<=j<9, 0<=k<3.

## Independent exact enumeration

The first integer matrix implementation and independent polynomial/vector JavaScript implementation agree on the following counts:

| conjugation r | cube identity | outside <T> | fixes H pointwise | fixed space H exactly | all 27 matrices meet fixed-space tests |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1 | 81 | 78 | 78 | 52 | 0 |
| 4 | 243 | 243 | 81 | 54 | 54 |

The group test requires each nonidentity order-three element to fix exactly H and each order-nine element to have fixed dimension one, as proved by the regular Jordan form. The JavaScript computation checks fixed vector counts on all 2187 vectors, while the C++ one uses modular matrix rank.

Every survivor has one singleton and four length-three projective orbits in H and forty length-27 orbits outside H (the action outside H is free, including on directions). The four local shorts in H form an invariant quadrangle, so they must comprise the singleton and a length-three orbit. There are exactly three compatible quadrangles. Of the forty free orbits, exactly 27 are themselves caps; for each of the three fixed quadrangles, all 27 individually extend it to a cap.

Since the short cap must have 112 points, four distinct free orbits are necessary. The C++ implementation does a direct full-union cap recursion over the possible orbits, pruning only by the cap property and remaining orbit count. Across the 54 groups and 162 fixed quadrangles it visits 12840 nodes and finds no completion. The independent JavaScript code computes all orbit-pair secant hit sets, then explicitly tests every four-orbit subset. A pair with hits in either of its own or either fixed orbit is forbidden. A triple of distinct free orbits is forbidden if one meets the secants of the other two. These tests, along with the individual orbit tests, exhaust every possible collinear triple. It checks exactly 54*3*binom(27,4)=2843100 four-orbit subsets and finds zero completions.

Both executions exited zero. Published independent verifier: verify-order27-exponent9.mjs, commit 1de3db781f1854fafe2ad757764de6014401d316, Git blob 968dd8f3605d73fb605ed2e42293b28dd174d5e2, SHA256 2a2a04f3b68fc528b609df4bf2376f2a5b22f47b283bfe4c6198b0647b745543. Reproduce with Node v22.16.0 using node verify-order27-exponent9.mjs. The independent C++ source, Python preliminary normalizer census, output and hashes are archived locally.

Hence a group of order 27 with an order-nine element is impossible. The previous argument excludes exponent-three order 27. Since the full linear group is a 3-group of order dividing 27, it has order at most nine. This conditional result leaves possible order-nine, order-three, and trivial linear groups; no full construction, Lean kernel acceptance or upstream submission is asserted. No constructive lane reservation was modified.
