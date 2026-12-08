# A hereditary logarithmic upper horizon for native-centre rectangles

This complements NativeCentreRectangles.md (lower logarithmic band) and InverseAgeNativeStencil.md (single driver stencil thinning). It gives a uniform upper horizon on ONE infinite genuine subrow, conditional on the existence of a bounded-cubic parent; it is not a proof that such a parent exists or is impossible. No lacunary donor or independently chosen finite model is needed for the conditional result. We permit adaptive choice of every driver, every shift, every old cohort and every external-centre subset after thinning.

## 1. Finite unrestricted-cohort survival inequality

Let A be a finite ordinary integer B_h set (repetitions permitted in the defining B_h property), h>=2, with m sites in [0,V]. Independently retain each site with probability theta in (0,1). Fix a t-site driver group G and a vector of k integer shifts z_j. For each q in A\G and each j,p in [k] x G, look for a distinct-site h-word U_{j,p,q} in A with

    p + sum(U_{j,p,q}) = z_j + q.

There is at most one such word, by B_h. Call q eligible if all htk anchors in these words are distinct, outside G, and outside {q}. This eligibility rule is weaker than requiring all old cohorts to be disjoint from the whole set of external centres. It still includes every rectangle of NativeCentreRectangles.md, even if its old cohorts were selected adaptively. For upper bounds only demand survival of its anchors; do not demand survival of the drivers or the external q. Write S for the number of eligible q whose anchors survive. If v is the number of initially eligible q, put r=tk and pi=theta^(h r). Then

    E S = v pi,
    E exp(lambda S) <= (1-pi+pi exp(r lambda))^(v/r),   lambda>=0.

In particular

    Pr(S >= 2 v pi + r u) <= exp(-u),  u>=0.            (1)

Proof of the incidence assertion. For a fixed j,p, words for different q,q' are disjoint: if they share a site a, cancel a from U_q+q'=U_q'+q, leaving equal h-words. The right side contains q, the left does not, since U_q excludes q and q'!=q. This contradicts B_h. Hence an anchor is used by at most r different q, even without a preassigned disjoint partition into cohorts. At each eligible q, the survival indicator I_q reads exactly hr distinct independent Bernoulli bits; it has success probability pi. The family is read-r (each independent bit appears in at most r indicators).

For completeness, the needed product inequality is elementary. For nonnegative functions f_i on independent coordinates, with each coordinate used by at most r functions, E prod f_i <= prod (E f_i^r)^(1/r). Integrate over one coordinate, apply Holder with exponent r to the functions using it (pad with constant functions 1), replacing each with its conditional L^r norm. Iterate on remaining coordinates; the final L^r norm equals the original full L^r norm. Apply to f_q=exp(lambda I_q). This gives the displayed bound. At lambda=1/r, log(1+pi(e-1)) <= pi(e-1) < 2pi; Markov gives (1).

If the old cohorts are fixed in advance, disjoint, and restrict each j to its own cohort, a bit is read at most t times, and (1) holds with r in the error term replaced by t, while pi stays theta^(h t k). The unrestricted version deliberately pays the additional k to allow all possible later choices of old cohorts.

## 2. Uniform optimization over every integer rectangle in a prefix

Every useful shift lies in [-V,(h+1)V]: from z=p+sum(U)-q. Thus there are at most B=binom(m,t)((h+2)V+1)^k possible group/shift choices. (If B=0 no rectangle exists.) Every rectangle with t drivers, k shifts and R external sites surviving the thinning satisfies R<=S for its particular choice. By (1) and a union bound, with probability at least 1-exp(-u), SIMULTANEOUSLY for all these choices,

    R <= 2 m theta^(h t k) + tk (log B + u).           (2)

No factor for selecting arbitrary old cohorts, centre subsets, or choosing them in response to the actual erased sites occurs. Uniqueness of the original h-sum label is the reason: their words were already determined by the group, shift vector and q. No integer label independence is assumed.

We stress the restriction that the htk old sites at any fixed q are distinct, as in the aligned theorem. Different q may reuse old sites, and the proof handles all allowed reuse. The argument also allows negative shifts, arbitrary nonconsecutive ranks, and unordered driver groups. If a rectangular system uses repeated shifts with the same p,q, it cannot be eligible for k>1 because uniqueness forces the same word; including such shift vectors in B is harmless.

## 3. A genuine infinite hereditary upper phase, if the parent exists

Assume an infinite increasing ordinary B_h row a_i with a_i<=D i^h (1-based) and D>=1. Independently retain each site with probability theta. Almost surely the retained subrow b_i is again genuine B_h, and b_i<=D' i^h for a finite D': by the strong law the original index of b_i is eventually at most 2i/theta, and finitely many initial indices can be absorbed into D'. This is a true hereditary operation on a single parent, not a finite-model compactness assumption.

Set C=2/(h log(1/theta)) and L_m=ceil(C log m) for dyadic m sufficiently large. In the initial m original sites V<=D m^h. Simultaneously apply (2) to all 1<=t,k<=2L_m with L_m<=tk<=2L_m, using u=4 log m. The first term is at most 2/m. Since log B <= t log m+k log((h+2)D m^h+1)=O_{D,h,theta}((log m)^2), the error term is O_{D,h,theta}((log m)^3). The total probability of any failure for this dyadic m is at most (2L_m)^2 m^(-4), a summable series. By Borel-Cantelli, almost surely for every sufficiently large dyadic m, every such rectangle has at most O_{D,h,theta}((log m)^3) centres.

The upper conclusion holds for ALL larger arities tk>=L_m, not only those in the union. Given positive integers t,k with tk>=L_m, choose t'=min(t,L_m) and k'=ceil(L_m/t'). Then t'<=t, k'<=k, and L_m<=t'k'<=2L_m. Restrict to t' drivers and k' shifts, leaving every external centre. The reduced rectangle still meets the distinctness rule and was covered by the union. For a nondyadic prefix take the next dyadic m; after enlarging the constant in the logarithmic threshold, the conclusion applies to every original prefix. Passing to retained rank n is harmless: almost surely its first n sites lie in the original first ceil(2n/theta) sites for large n. Thus there exists a single genuine bounded-price subrow with the following property:

    For all sufficiently large n, every aligned native-centre rectangle
    using its first n sites, with t k >= C' log n and distinct anchors
    at each centre, has at most K (log n)^3 external centres.

Here C',K are finite constants depending on the thinning and parent budget. One may take any C'>C (for sufficiently large n), since the dyadic rounding and constant rank inflation add only O(1) to log n. For every theta in (0,1) this result is conditional only on the same original hypothetical parent. In particular C can be made as small as desired by thinning more severely, but the new cubic price grows and the lower-horizon constant in NativeCentreRectangles.md also changes. It is NOT valid to compare the old parent's lower constant with the new subrow's upper constant. The lower and upper results show that logarithmic total arity is the genuine scale of this type of hereditary rectangle extraction; the critical intermediate constants or a different exact incompatibility remain open.

## 4. Exact verification scope

The companion regression verifies the read-r product moment inequality at lambda=log 2 using exact rationals, the survival mean, the per-site incidence cap, and actual integer B3 rectangles including diagonal Latin anchor reuse. For planted integer examples, a balanced integer embedding is used only to test the finite identities, not to establish cubic density. The proof above of the infinite conditional result uses ordinary probability (strong law and Borel-Cantelli); neither finite arithmetic nor the written argument constitutes a Lean kernel certificate. No claim of an integer counterexample or upstream root proof is made.
