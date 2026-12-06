# Uniform obstruction to polynomial graph lifts at the random-flat threshold

Internal research for Erdos161.erdos_161.parts.i; not a proof of the root. Builds on RANDOM_FLAT_THRESHOLD.md, the exact collision-grid law, and the bounded-degree support argument in QUADRATIC_OBSTRUCTION.md. Prior methodology: Cohen–Tal, *Two Structural Results for Low Degree Polynomials and Applications* (arXiv:1404.0654), studies constant subspaces of low-degree polynomials; Janson's inequality in its overlap-including-diagonal form is stated in Rossman, https://www.math.toronto.edu/rossman/approx-sunflowers.pdf, Theorem 6. We use the standard weaker factor-1/2 version. No external novelty claim.

## 1. Quantitative statement

Let V=F2^m and independently choose fair old signs t(L) for all 2-dimensional linear subspaces L. For any graph g on V with symmetric zero-diagonal Boolean label, normalize it by its cut at zero:

    p(x,y)=g(x,y)+g(x,0)+g(y,0).

Assume the algebraic degree of the unique multilinear polynomial p in its 2m coordinate bits is at most D. The graph may be chosen *after* observing t, and g itself need not have bounded degree. For integers d>=2 and D>=0 define

    L(d)=(2^d-1)(2^d-2)/6,
    C=3 sum_{r=0}^{min(D,2d-2)} (D-r) binom(2d-2,r),
    A=d(C+1), M=sum_{r=0}^{min(D,2m)} binom(2m,r),
    lambda=m-2d-L(d)/d.

If m>=C+d and lambda>=1, then with probability at least

    1 - 2^M exp(-2^(2 lambda-A)/256)

EVERY such graph lift has a compatible (d+1)-dimensional linear flat H x F2 (the flat H may depend on the graph). In fact H can be chosen with all old line signs zero and p identically zero on H x H. This is a uniform statement against adversarially chosen bounded-switch-degree graphs, not just independently sampled random graphs.

## 2. Many graph-zero subspaces, with exact degree budget

Fix any Boolean polynomial p of degree at most D with p(0,0)=0. (Symmetry is not needed for this counting step.) Suppose H_j is a j-dimensional linear space on which p vanishes on H_j x H_j. Write h(z)=sum z_i e_i in a basis. For each (epsilon,eta) in {(1,0),(0,1),(1,1)}, expand

    p(h(z)+epsilon v,h(w)+eta v)

as a multilinear polynomial in the bits z,w,v. Its coefficients in z,w, indexed by subsets I of the 2j coefficient variables, are polynomials c_I(v) of degree at most D-|I|. All vanish at v=0 by the induction hypothesis. Terms with |I|=D thus vanish identically. Coefficients with |I|>D vanish automatically. Substitution of linear forms and Boolean multilinear reduction cannot increase total degree.

The polynomial

    F(v)=product over the three pairs and |I|<=D of (1+c_I(v))

is the indicator of simultaneous vanishing of the three restrictions, and has F(0)=1. Its degree is at most C_j=3 sum_{r=0}^{min(D,2j)} (D-r) binom(2j,r)<=C. The fourth pair (0,0) is automatic. Thus F(v)=1 exactly when p vanishes on (H_j+<v>)^2, allowing v in H_j as well.

A nonzero Boolean polynomial of degree <=c in m variables has at least 2^(m-c) nonzero evaluations: induct on a variable on which it depends, writing f=A+x_i B. For every assignment with B=1 exactly one of the two evaluations is 1, and B has degree <=c-1. The constant case is immediate. Apply this to F. Since m>=C+d and j<=d-1, at least 2^(m-C)-2^j>=2^(m-C-1) admissible vectors lie outside H_j.

Starting at H_0={0}, there are at least 2^(d(m-C-1)) ordered independent d-tuples producing p-zero spaces. Each d-space has at most 2^(d^2) ordered bases. Hence the family P of p-zero d-spaces satisfies

    |P| >= 2^(d(m-C-1-d)).
    |P|/[m d]_2 >= 2^(-A)/4.

The second inequality uses the Gaussian binomial upper bound [m d]_2<=4*2^(d(m-d)), as established in RANDOM_FLAT_THRESHOLD.md.

## 3. Janson bound with one density loss, not two

For H in P let E_H be the event all L(d) old line signs in H are zero. This is a monotone cylinder event in independent Bernoulli variables indicating zero old signs. Its probability is q=2^(-L(d)). For H,K with intersection dimension h, their joint probability is q^2 2^L(h), because their common direction planes are precisely those in H intersection K. The events share a variable iff h>=2; this includes H=K.

Let mu=|P|q and Delta=sum over ORDERED H,K in P with h>=2 of P(E_H and E_K), including the diagonal. Janson yields P(no E_H)<=exp(-mu^2/(2 Delta)). In particular

    Delta/mu^2 = E_{H,K uniform in P}[ 1_{h>=2} 2^L(h) ].

For a fixed H in P, a uniform d-space K in the whole Grassmannian has intersection dimension h with probability at most 16*2^(-h(m-2d+h)): union bound over the h-spaces in H and the exact probability one lies in K. Conditioning K on membership in P costs at most the reciprocal density, 4*2^A. This is uniform in H, so there is no need to condition a second time or square that loss.

Since L(h+1)-L(h)=(4^h-2^h)/2 is increasing for h>=0, L(h)/h<=L(d)/d for 1<=h<=d. Therefore

    Delta/mu^2 <= 64*2^A sum_{h=2}^d 2^(-h lambda)
                <= 128*2^(A-2 lambda)     (lambda>=1).

Janson gives failure at most exp(-2^(2 lambda-A)/256). The unique multilinear representation has at most M coefficients, so there are at most 2^M candidate p, even counting nonsymmetric polynomials. Union bound establishes the uniform claim. This argument uses monotone all-zero old labels, rather than attempting to apply Janson to the nonmonotone compatibility events of the preceding random-flat theorem.

## 4. Why this produces a compatible lift flat

When H is in P and E_H occurs, old triple signs on H are all zero, and on H the graph g equals a vertex cut because p vanishes there. In the binary extension, the crossing directions of H x F2 correspond exactly to graph edges in H. Every crossing triangle sum of g is zero, as is every crossing four-cycle. The 3+1, 1+3, and 2+2 tetrahedron tests from affine/README.md therefore all vanish, as do tetrahedra in either half. Equivalently the grid equations hold with alpha=beta=0 and p_grid(a,b)=g(a+b,0). The lifted flat is compatible; it need not be monochromatic in the original graph gauge. This distinction matters for the pair-switch strategy.

## 5. Asymptotic consequence

Take fixed epsilon,delta in (0,1), d tending to infinity, m=ceil((1+epsilon)L(d)/d) (or larger), D<=floor((1-delta)d). Then C <= 3D sum_{r<=D} binom(2d-2,r)=2^((2-o_delta(1))d) with a fixed strictly positive saving in the exponential rate (standard binary entropy bound; more precisely rate at most 2 H_2((1-delta)/2)+o(1)<2). Hence A=o(L(d)/d). We have lambda asymptotic to epsilon L(d)/d at the lower endpoint and log2 M=O(D log m). The negative exponential in the probability bound dominates M ln 2, also for any larger m: the linear growth of 2 lambda in m dominates the logarithmic growth of log2 M. Consequently with probability 1-o(1) a random old template forces a compatible 2^(d+1)-set in every graph lift whose normalized Boolean degree is <=(1-delta)d, even when selected adversarially after observing the old template.

The leading dimension scale L(d)/d~4^d/(6d) is the same as the preceding random-compatible-flat threshold (the difference D(d)=L(d)-(2^d-1-d) is lower order). The construction regime m/4^d unbounded is far above it. Low-switch-degree nonlinear choices cannot rescue random old direction templates in that regime. Further optimization of entropy deficits is unnecessary for excluding this family.

The statement is NOT a deterministic result for every old template, and does not exclude arbitrary high-degree switching classes. Nor does it establish a general 3-uniform Ramsey upper bound. To advance toward a root solution, either exploit specially engineered nonrandom old labels or move to high-degree graph choices; the next quantitative question is whether an analogous uniform obstruction holds for small algebraic/circuit complexity without degree restrictions.

## 6. Verification scope

Analytic proof; exact executable tests of coefficient degree budget, subspace extension counts, Gaussian overlap, and the resulting lift parity are separate supporting checks, not a stock Lean proof of the asymptotic result. No original upstream credit sought. Historical W99 priority exclusions and W72 signed receipts unchanged.
