# Star reduction: separate template degree from switch-row degree

This sharpens RESEARCH.md in the same handoff. In particular the allowed polynomial part of an arbitrary adaptive switch can now have degree O(sqrt(m)), rather than just bounded degree, without losing the deterministic sqrt(m) monochromatic lower bound. All algebra is over F2.

Retain the notation and hypotheses of RESEARCH.md, but keep d0 (template degree) and d1 (switch-row polynomial degree) separate, and d=max(d0,d1). For s=k-1 and b=s-1 (affine-independent) or floor(log2 s) (ordinary), replace its bound (1) by the always no-larger bound

    D_star = sum_{h=0}^{min(R,s-1)} binom(R,h)
        V(m, d0*binom(s-1,2) + d*(s-1-h) + b).            (2)

Here V and the evaluation rank convention are as before. At most D_star anchors fail to belong to a k-point zero clique of the respective type. In particular if |X|>D_star, the appropriate clique exists.

Proof: fix an old clique A of t vertices and choose a pivot a in A. Define H_uv(x)=Q((u+v) wedge (u+x))+Q(0)+g(u,v), so C(u,v,x)=H_uv(x)+g(u,x)+g(v,x). The pair conditions C(u,v,x)=0 for all pairs are EXACTLY equivalent to the t-1 star equations

    C(a,u,x)=0 for u in A minus {a},

and the binom(t-1,2) compatibility equations

    H_uv(x)+H_au(x)+H_av(x)=0 for u,v in A minus {a}, u!=v.

Indeed the second expression equals C(u,v,x)+C(a,u,x)+C(a,v,x), since each switch-row function occurs twice. Hence the indicator P_A of all pair conditions factors pointwise into the product of (1+compatibility expression) and the product of (1+C(a,u,x)). This is an exact identity of Boolean functions, not a probabilistic argument. Every compatibility factor has coordinate degree at most d0 and NO switch-row features. Each star factor is a coordinate polynomial of degree at most d plus a linear form in the R features. Expanding their product, a feature monomial of degree h uses at least h of the t-1 star factors, so has coordinate degree at most d0*binom(t-1,2)+d*(t-1-h). Multiply by the old isolating polynomial of degree at most b and use t<=s to obtain (2). The remainder of the delta-function argument is unchanged. The new bound is at most the old one, since d0<=d and binom(s-1,2)+(s-1)=binom(s,2), and its feature cutoff is no larger for s>=1.

In the full space X=F2^m with no residual features R=0, the independent-clique criterion simplifies to

    d0*binom(k-2,2) + max(d0,d1)*(k-2) + k-2 < m.

This can also be obtained directly by applying Chevalley-Warning to the star-reduced system on an affine complement through the anchor. The punctured evaluation method gives the stronger arbitrary-subset and residual-rank statements simultaneously.

For fixed d0, fixed beta,gamma>=0, and alpha in (0,1], assume |X|>=2^(alpha*m), log2(max(2,R))<=beta*sqrt(m), and d1<=gamma*sqrt(m)+O(1). For sufficiently small c>0 put a=d0*c^2/2+gamma*c; choose a<1/2 and H_2(a)+beta*c<alpha (for a=0 use H_2(0)=0). Then k=floor(c*sqrt(m)) gives log2(D_star)<= (H_2(a)+beta*c+o(1))*m, by the same binomial estimates as before. Thus an affine-independent monochromatic clique of size at least c*sqrt(m)-1 is forced, even under arbitrary adaptive selection of the feature functions, row polynomials and switch. The bound holds deterministically for every Q of the stated degree, not merely typical Q. For d0=2 on the full space, a hypothetical sequence avoiding sqrt(m)-scale cliques must have either residual row-rank greater than 2^(C sqrt(m)) for every fixed C or lack any decomposition with row-degree O(sqrt(m)), along the relevant subsequence. This is a necessary condition, not an obstruction to all high-rank switches.

The sharper criterion suggests a concrete next direction: exploit local compatibility to bound the degree/Schur-product rank of the star equations themselves, rather than controlling the full switch matrix. Only t-1 star equations carry the unknown adaptive switch, while the quadratic-in-t compatibility budget is independent of it. The current theorem does not bound unrestricted adaptive star functions and cannot decide Erdos161(i). No originality or submission claim.
