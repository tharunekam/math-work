# An explicit large-palette bound for Erickson's conjecture

**Theorem.** For every integer m≥3 and every integer c≥5000m, there is an exact c-edge-coloring of the countably infinite complete graph such that every countably infinite induced complete subgraph avoids exactly m colors.

Stacey and Weidl proved that each fixed m has a sufficiently large threshold for c. Ranđelović proved that for sufficiently large m every c>m works. His Lemma 8 and Theorem 3 use locally sparse systems of four-sets, opposite-edge identifications and a parity gap, following Stacey and Weidl's Lemma 4 and Theorem 3. Here the four-part sampling model supplies explicit constants and the checked lower range supplies the small cases. This gives a uniform numerical threshold. The estimate supplies a sufficient constant for all target sizes. [Stacey and Weidl, 1999](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Sections 3–4](https://arxiv.org/html/2512.04233v1#S3).

## Four-part incidence bound

Write T(n)=n(n−1)/2. For an integer S≥2 put r=ceil(S/2). If q≥max(492,16S), there is a system of at least 6q+5 four-sets on four disjoint classes of q points each. Each set uses one point in every class. Distinct sets share at most one point, and every S points contain fewer than r sets.

Sample M=6q+floor(q/4) supports independently and uniformly with replacement. Count a bad pair when two choices agree in at least two coordinates. Its probability is at most 6/q² by a union bound over coordinate pairs. Since M≤25q/4, the expected number of such pairs is less than 1875/16.

For any given S points, let their four class sizes be s₁,…,s₄. Each draw belongs to that set with probability s₁s₂s₃s₄/q⁴≤(S/(4q))⁴. Count a bad event for each S-set and each r-tuple of distinct draw indices all of whose supports lie in it. The expected number of these events is at most

```text
C(4q,S) C(M,r) (S/(4q))^(4r).
```

Put t=q/S≥16 and use C(a,b)≤(ea/b)^b. Since r≥S/2, the second binomial and the probability factor together are at most B^r with B=(25et/2)/(4t)^4<1. Replacing r by S/2 in the exponent bounds the display by ((4et)√B)^S. The square of its base is 25e³/(32t)≤25e³/512<1. The last inequality follows, for instance, from e<68/25 by summing its series through 1/5! and bounding the rest by a geometric series. Hence the expected number of dense events is less than one.

The expected total of both kinds of obstruction is less than 119. In some sample the integral number is at most 118. Delete at most one draw per obstruction. At least M−118≥6q+5 supports survive, since floor(q/4)≥123. If r supports span fewer than S points, their union extends to an S-set. The construction has therefore removed all locally forbidden families. Every smaller number of supports is available by deletion.

## The omitted palette

The previously proved lower range covers 3≤m≤809. The established triangular-plus-one and triangular-plus-two families cover m=T(j)+1 and T(j)+2 for larger m. Their constructions and credits are recorded in [the coverage index](../symbolic-coverage.json). It remains to take m>809 outside those two families. Let k be the least order with T(k)≥m. Then k≥41 and T(k−1)+3≤m≤T(k).

Choose h∈{1,2} so x=m−h has parity opposite to T(k), and set S=k+1. For every n≥64S write n=4q+a with 0≤a≤3. Use the preceding system on 4q anchors and leave the a extra anchors outside all supports. Its capacity E satisfies 2E≥2(6q+5)≥3n.

Starting with all finite edges colored differently, identify the two opposite cross-edge pairs of each retained four-set as in [the alteration construction](alteration-proof.md). Each pair gets its own color. Distinct four-sets have disjoint edge sets. An induced s-anchor set containing F full supports consequently has exactly T(s)−2F colors. At s≤k−1 this is at most T(k−1)<x. At s=k it has the wrong parity. At s=k+1 it is at least T(k+1)−2(r−1)≥T(k+1)−k=T(k)>x. Monotonicity excludes x on larger anchor sets.

## The prescribed total

Let N=64(k+1). We claim T(N−1)+2<5000m. It suffices that 2048(k+1)²+2<5000(T(k−1)+3). The difference on the two sides is positive at k=41, its first difference at 41 is positive, and its second difference is 904. It stays positive for every larger k.

For c≥5000m let n be the least order with T(n)≥c−h and T(n) of the same parity as c−h. Since c−h>T(N−1), we have n≥N. In either parity class, consecutive admissible orders differ by at most three. Thus 0≤T(n)−(c−h)≤3n−6. Retain exactly (T(n)−(c−h))/2 supports, within the capacity above. The full finite graph has c−h colors, and every induced finite graph avoids m−h.

For h=1 use a single fresh color on all edges meeting the infinite tail. For h=2 give the anchor-to-tail edges and the tail-to-tail edges two distinct fresh colors. Every infinite vertex set contains infinitely many tail vertices. If it contains an anchor its palette has its internal size plus h. A tail-only set has one color. This realizes exactly c and excludes m.

[quantitative-bound.mjs](quantitative-bound.mjs) checks the rational constants, symbolic polynomial differences and all applicable parameter choices through m=100,000. Run `node quantitative-bound.mjs` to reproduce [the recorded arithmetic checks](quantitative-bound-report.json). The proof of the quantified result is the argument above. The proof and arithmetic are research materials awaiting native Lean formalization.
