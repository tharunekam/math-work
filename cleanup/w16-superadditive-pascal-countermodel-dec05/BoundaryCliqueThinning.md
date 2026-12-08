# Triangle-thinned clique extension from actual graph codegrees

Independent W16 cleanup generation 9. This note follows BoundaryBlueHoleEnvelope.md. The primary W16 branch is untouched. It bridges arbitrary holes to **actual blue cliques**, not to a full length-p clique chain. The classical Shearer independence theorem is an explicitly attributed external mathematical input, not a new Lean result.

## 1. Finite thinning with no concentration assumption

For a finite simple red graph H on h vertices, write E for its edge count, T for its triangle count, d=2E/h (when h>0), and alpha for its independence number, i.e. the maximum blue clique in its complementary color. Let

    f(x) = (x log x - x + 1)/(x-1)^2, x>0, x!=1;
    f(0)=1, f(1)=1/2.

Shearer's 1983 triangle-free bound is alpha(J) >= |J| f(2e(J)/|J|) for every nonempty triangle-free graph J. Reference: J. B. Shearer, A note on the independence number of triangle-free graphs, Discrete Mathematics 46 (1983), 83–87; see also Lemma 4.1.3 of Yuval Wigderson, Ramsey Theory, Spring 2024, https://ywigderson.math.ethz.ch/math/static/RamseyTheory2024LectureNotes.pdf and the introduction of Davies–Jenssen–Perkins–Roberts, https://eprints.lse.ac.uk/86642/1/Davies_Average%20size%20of%20independent%20sets_2018.pdf . The analytic identity f(x)=integral_0^1 (1-u)/(1+(x-1)u) du shows f is nonnegative, decreasing and convex on [0,infinity), using continuous endpoint values. Also f(x)~log(x)/x as x->infinity.

For any sampling probability 0<q<=1 such that X=hq-q^3 T>0, we claim

    alpha(H) >= X f(2 q^2 E / X).                            (1)

Sample each vertex independently with probability q. For each sampled set S, delete a vertex from a remaining triangle repeatedly until the induced graph J is triangle-free. There are at most T(S) deletions, since each removes at least one distinct original triangle and creates none. Set N'=|J|, E'=e(J). Exact incidence expectations give E[N']>=hq-q^3 T=X and E[E']<=q^2 E. Put A=E[N']>0, B=E[E']. Shearer's theorem for each nonempty outcome and weighted Jensen, with weights Pr(S) N'/A, give

    alpha(H) >= E[N' f(2E'/N')] >= A f(2B/A),

where an empty outcome contributes zero. Since A>=X, B<=q^2 E and f is decreasing and nonnegative, A f(2B/A) >= X f(2q^2 E/X). This proves (1) without a concentration assumption, and holds at every finite h. The weighted Jensen step is important: taking an expected degree ratio directly would not be valid.

If every red edge has at most t common red neighbors, the exact triangle count 3T=sum_{red edges uv} codeg_R(u,v) gives 6T<=h d t. Therefore if q^2 d t<6,

    alpha(H) >= hq(1-q^2 d t/6) f(qd/(1-q^2 d t/6)).          (2)

Here the right-hand side follows from (1) and monotonicity of x f(y/x) in x>0 for y>=0. The case d=0 poses no problem, since f(0)=1.

This inequality also applies to **genuine Ramsey avoiders**: if H has no red K_r or blue K_s with r>=3, s>=2, take t=R(r-2,s)-1, since the common red neighbors of an actual red edge avoid red K_(r-2) and blue K_s. Then the right side of (2) is <=s-1. This is a valid finite constraint involving actual off-diagonal Ramsey numbers and actual red edges. It does not imply a separated-scale inequality; in the ordinary dense case d/t need not tend to infinity.

## 2. Hereditary codegree bound and actual blue clique extensions

If every distinct pair in H has red codegree <=t (not just red edges), double counting ordered wedges yields

    sum_v deg(v)(deg(v)-1) <= t h(h-1).
    d^2 <= d+t(h-1).

Consequently d<=D=1+sqrt(th), since if d>1+sqrt(th), d(d-1)>th, a contradiction. In (2) we may use D in place of d: this decreases the retained factor and increases the argument of the decreasing f.

Now consider the arbitrary-pin polarization equality regime of BoundaryUniformDegrees.md and BoundaryMesoscopicMixing.md: N(log p)^2/p^3 -> c>0, L/p->lambda, lambda+4c=1. Work on the good set G, of size g~c p^3/(log p)^2, where each majority vertex misses at most p/log p red edges to the minority class. By the earlier pair cap, every distinct pair in G has red codegree within G <=t_p := p-L+2p/log p, with t_p~4cp. This is a hereditary bound on every induced subset, not a random graph model.

For any fixed delta>0, consider ANY U subset G with size h>=p^(1+delta). Uniformly over these sets, put D=1+sqrt(t_p h), q=1/(sqrt(D t_p) log p), eps=1/(6(log p)^2). Then q<=1 eventually and q^2 D t_p/6=eps. Apply (2):

    alpha(H[U]) >= hq(1-eps) f(qD/(1-eps)).

Here qD~(h/t_p)^(1/4)/log p tends uniformly to infinity, h/D~sqrt(h/t_p), and log(qD)=(1/4)log(h/t_p)-log log p+o(1). Thus

    alpha(H[U]) >= (1/4-o(1)) sqrt(h/t_p) log(h/t_p),          (3)

uniformly in U (for each fixed delta). The o(1) is a lower-bound error, not a claim of sharpness.

In particular G contains an ACTUAL blue clique of size at least (1/4-o(1))p: insert h=g, sqrt(g/t_p)~p/(2 log p), log(g/t_p)~2 log p into (3). If Q is an actual blue clique and its common blue neighborhood in G contains such a U, the clique found in U extends Q disjointly, with every crossing edge blue. This supplies a genuine clique-only extension in the hereditary large-hole range. The earlier greedy arbitrary-pin chain does not itself yield such an extension. In addition, for h>=g/2, (3) gives at least (1/(4 sqrt(2))-o(1))p; iterating disjoint extraction while at least g/2 vertices remain packs at least floor(g/(2 floor(p/8))) disjoint blue cliques of size floor(p/8), for sufficiently large p.

## 3. Exact scope and obstruction

The finite thinning inequality (2) uses actual graph edge codegrees and can be applied to genuine Ramsey avoiders as stated, but in the polarization setting the linear clique lower bound is only about p/4. It neither forces a blue K_p nor guarantees that a clique of a positive fraction of p pins has a common blue hole of exponent 3-2k/p. The arbitrary-pin hypotheses are stronger than genuine Ramsey avoidance. The asymptotic equality regime is a hypothesis, not a proven extremal construction. This does not settle either Erdős 77 goal.

The standalone replay checks exact triangle and wedge budgets on all induced subsets of all labeled graphs of orders 1–6, exact sampling expectations and deterministic triangle deletion for q=1/2 (and q=1/3 through order five), and a separately labeled floating point diagnostic of (1) against the exact independence number. The mathematical proof establishes the general bound; the finite numeric comparisons are not a proof. CliqueThinningAlgebra.lean is a draft of three finite scalar transfers, not a formalization of Shearer's theorem or Jensen or (1)–(3). Its pinned workflow must pass before the three scalar statements are called verified.
