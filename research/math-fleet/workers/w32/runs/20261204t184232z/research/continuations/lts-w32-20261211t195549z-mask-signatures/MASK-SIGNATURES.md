# Strict-or-equal valuation signatures for nonuniform and correlated context masks (research only)

Run lts-w32-20261211t195549z-mask-signatures. Resume exact worker head 6fd487c09037ffadafa492753d91f42b35a4d501. Generation 138 remains owned by lts-w32-20261211t185120z at the start; this is a disjoint continuation of the delegated balanced-construction research, not a takeover or aggregate change.

## Setup

Use the INDEPENDENT-CONTEXTS.md construction at that head. L>=2, pairwise coprime private variable norms p_i=N(P_i), q_i=N(V_i), with P_i=1+ib_i,V_i=1-3ib_i; F_i(0)=p_i V_i,F_i(1)=q_i P_i. Context j has distinct odd split primes r_j=N(U_j),s_j=N(W_j) coprime to all private norms. C_j(k,l)=U_j^(m+l) bar(U_j)^(2m-k) W_j^(2m-l) bar(W_j)^(m+k). Allow any nonempty common context mask M subset of ([0,m]^2)^g, even correlated across groups. A consists of products with even radial word parity, B the negatives with odd parity. The previous injectivity and disjointness proofs apply verbatim: each color has n=2^(L-1)|M|. Same-context one-bit-flip labels have exactly (2^L-1)|{(l_j-k_j)_j : (k,l) in M}| labels, by the existing exact norm identity. This is NOT the full palette.

## Global signature decoding

For a pair of context words c,C, call a coordinate admissible when the two (k,l) counts are equal, or both coordinates differ strictly. Discard pairs with a single tied coordinate. In the latter (both strictly different) case let x=min(l,l')-max(k,k'), y=min(k,k')-max(l,l'). In the former case record the symbol E. Call the resulting vector S(c,C). Let R(M) be the number of distinct admissible signatures from actual pairs in M x M, not an envelope.

Fix the radial mismatch at i=1 with A bit 0 and B bit 1; there are 2^(L-2) choices of the remaining bits of even parity. Pick one context pair for every attained S. At r_j,s_j the valuations of the two summands before addition are given by the two split-component exponents of C_j, all other factors being units. For a strict coordinate no cancellation is possible in any component, hence (v_r(D)-3m,v_s(D)-3m)=(x,y) exactly. Moreover x+y=-(|k-k'|+|l-l'|)<=-2; x-y=(l-k)+(l'-k'). For equal counts all four component valuations have at least the shared exponent, so v_r(D)+v_s(D)>=6m. Thus the actual label distinguishes E from every strict pair, and decodes x,y when strict. This avoids needing any noncancellation assertion at a tie. Single ties are deliberately excluded.

Once S is decoded, its selected context pair is fixed. The remaining common radial product factors from the displacement; its norm is a product of independent private norms, one choice p_i^2 q_i or q_i^2 p_i for each remaining bit. The residual norm for the fixed mismatch row and fixed context pair is positive and constant, so equality cancels it and recovers every bit. Thus the selected witnesses are actual, pairwise distinct full-palette labels, and

K >= 2^(L-2) R(M).

If M is a Cartesian product of local masks M_j, R(M)=prod R(M_j). This generalizes the prior strict single-corner result without a fixed anchor; it does not depend on magnitude separation or context rank.

## Exact rectangle signature count

For local mask [0,a] x [0,b], a,b>=1, shift a strict signature to X=x+a,Y=y+b. Necessarily X,Y>=0 and X+Y<=a+b-2. Conversely choose l=min(X,b-1), k=min(Y,a-1), k'=a-X+l, l'=b-Y+k. If X<=b-1 then k'=a>k; otherwise Y<=a-2 and k'-k=a+b-1-X-Y>=1. Symmetrically l'>l. Thus the counts lie in the prescribed rectangle and realize (x,y). Every triangle point is attained. Including E yields exactly R=1+(a+b)(a+b-1)/2. For a=b=m>=3, R>= (m+1)^2; for m>=4 strict inequality. Hence K>=n/2 for every full independent square context grid with m>=3, including m=o(g); and for m>=4 the lower bound improves by (R/(m+1)^2)^g. For rectangles the same applies whenever R>= (a+1)(b+1). This includes a=1,b>=4. It does not require a large corner-interior proportion.

## Local arbitrary masks with repeated norm classes

Partition local M by d=l-k; let q be the number of nonempty classes, s the number of singleton classes. Within a class of size h, take its least k as anchor. The h-1 other points have both coordinates strictly different, and the resulting strict signatures are distinct, with x-y=2d. Different classes contribute disjoint such signatures. For each adjacent pair d<d' of occupied classes, any strict pair contributes one signature with x-y=d+d', which lies strictly between 2d and 2d' and cannot coincide with any within-class or other adjacent contribution.

If both adjacent classes have size >=2, a strict pair exists: two distinct points in the first class have both coordinates different. A point non-strict with both must be one of the two opposite rectangle corners; these two corners have distinct values of l-k. Hence the second fixed class contains at most one point non-strict with both; select another. At most 2s adjacent pairs have a singleton endpoint. Including E proves R(M)>= |M|-2s; in particular R(M)>=|M| if every norm class has size >=2. The latter condition excludes all products of diagonal bands with no singleton norm classes, even though the selected same-context palette may be exponentially smaller. More generally products of (1-2s_j/|M_j|)>0 factors yield corresponding lower bounds. No claim for masks with many singleton classes, shared private primes, or masks that depend on the radial word.

For diagonal masks k=l in every group, an admissible signature is simply the vector of absolute count differences (with E at zero). For arbitrary correlated binary diagonal masks, a fixed anchor determines every other word from that difference vector, so R(M)>=|M| and K>=n/2. For multilevel correlated masks, we do not claim this without proof; the general R(M) inequality remains valid. A fixed anchor is not always injective: the four count vectors (0,1),(1,0),(1,2),(2,1) have no injective absolute-difference pin. The global palette still has at least four labels in this example.

## Exact checks and limitations

The accompanying JS executable uses Gaussian integer arithmetic; separate local Python Cartesian replay matched all complete, selected, and signature counts. All 18 configurations are balanced and disjoint, every witness label is present in the complete mixed palette, every valuation assertion passed, and every one of 65,535 nonempty masks in [0,3]^2 satisfies the singleton inequality. The proof above is an ordinary mathematical proof reviewed by the same worker, not an external independent reviewer. The Lean file contains only candidate elementary interfaces; no local Lean or aggregate change. Context masks, seeds and controls selected by this worker; raw spectra may be nonprimitive, no squarefree subperiod radius assertion. No official root proof or submission.
