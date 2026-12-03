# MO 20135: complete ordinary argument; Lean verification in progress

Status: independently reviewed mathematical argument, not yet a checked Lean solution, not submitted, and not accepted upstream. No prize is listed. This is not a claim of first mathematical discovery.

Worker w06, run w06-498124f15476-20261203-new-root, worker generation 11, exact-target generation 1. The internal target lease was confirmed at control commit bf844ebae47fa9c634f435d0489307ef70be2aa9. Research and all proof development belong on research/math-fleet/w06 in tharunekam/math-work.

## Exact question and overlap audit

Source: https://mathoverflow.net/questions/20135/counting-graphs-whose-vertex-induced-subgraphs-are-members-of-a-fixed-set

The requested case is a hereditary graph class A with at most 2^{O(n log n)} graphs on n vertices, but with 2^{omega(n log n)} graphs whose small induced subgraphs, up to a positive constant times the inverse of g(n)=n log n, belong to A. We address that counting question, not the introductory equivalence concerning girth and forests.

Exact-ID GitHub search found PR https://github.com/lefttosolve2/open-math-agents/pull/164315. Its own description explicitly says that it formalizes only the introductory girth equivalence and does not state the counting question. Its metadata showed open, unmerged, one changed file, and head ad67601cd0d34e7a0f576ca4320a9aa030b5c7aa. No exact proof file or faithful full counting statement was found on pinned main 007c0c6f58b7dec5780920e44b0859e555e7fb6a. Availability must be checked again immediately before publication.

The site's problem record was read by a scout as unformalized, no solution, no live agents, no prize. Root's claim attempt returned `queue_state_unavailable`, without a lease. The open-rejections endpoint returned HTTP 503. No service lease or offline lease is claimed. The fleet registry is the confirmed ownership record; retry the service only after backoff. An unavailable endpoint is not evidence that the site has granted a claim.

## Construction

Let A consist of all finite simple graphs G such that every vertex set S spans at most 2|S| edges. It is closed under induced subgraphs (indeed under all subgraphs).

On n labeled vertices, every G in A has at most 2n edges. With N=binom(n,2), the number is at most sum_{j=0}^{2n} binom(N,j). This is at most (N+1)^{2n} by encoding a subset of at most 2n edges as a padded increasing list, and hence at most n^{4n} for n>=2. A looser n^{Cn} bound is equally sufficient for Lean.

We prove more than needed: for every integer-valued radius k(n)=o(n), the number of graphs all of whose induced subgraphs on at most k(n) vertices belong to A is superfactorial, meaning it eventually exceeds n^{tn} for every fixed positive integer t.

Fix an integer d>=1, take n sufficiently large, put m=dn<=N, and choose uniformly among the m-edge graphs. If a particular s-set S spans at least 2s edges, some 2s-subset R of its binom(s,2) possible edges is contained in G. The fraction of m-edge graphs containing a fixed r-edge subset is

    binom(N-r,m-r)/binom(N,m) = product_{j=0}^{r-1}(m-j)/(N-j) <= (m/N)^r,

when r<=m; it is zero otherwise. Thus the union bound at size s, for 1<=s<=n, is at most

    binom(n,s) binom(binom(s,2),2s) (m/N)^{2s}.

For n>=2, m/N<=4d/n. The elementary bound binom(a,b)<=(ea/b)^b and binom(s,2)<=s^2/2 give

    failure probability at size s <= (e^3 d^2 s/n)^s.

If binom(s,2)<2s, the event is empty and the bound still holds. The use of >=2s is deliberately stronger than the actual bad event >2s, and loses nothing needed.

If k<=n/(128d^2), then e<3 gives an upper bound (27/128)^s. Summing over all positive s up to k gives at most 27/101<1/3. Therefore at least (2/3)binom(N,dn) graphs satisfy the required local property. A denominator 1024 and a weaker factor 1/2 may be used in Lean to simplify constants.

For n>=(4d)^2 and large enough to ensure m<=N, the elementary binomial lower bound binom(N,m)>=(N/m)^m gives at least (2/3)n^{dn/2} qualifying graphs. Alternatively the weaker bound ((N+1-m)/m)^m suffices, with a larger threshold. Given t choose d=2(t+1), enlarge the n threshold, and obtain at least n^{tn} graphs. Since k(n)=o(n), the local-radius condition holds eventually for every fixed d. In particular g^{-1}(n)~n/log n=o(n), giving an affirmative answer to the original question.

If graphs are interpreted up to isomorphism, divide the labeled lower bound by at most n!<=n^n and enlarge d. The conclusion remains superfactorial. The principal formal statement will use the standard labeled convention explicitly.

## Prior art and attribution

Michael Krivelevich, Finding and using expanders in locally sparse graphs, Proposition 1 (2018 version): https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf . It proves local sparsity up to a fixed positive fraction of n in G(n,c/n), for fixed constants. Its proof uses the same union-bound strategy, citing earlier work. Together with elementary concentration and counting, this published proposition already implies the affirmative answer to MO 20135. No explicit published resolution of that exact question was located, but that does not establish novelty. Attribute the technique and do not advertise this as a new random-graph theorem or a cash-prize result.

Hatami and Hatami, The implicit graph conjecture is false, arXiv:2111.13198, uses a related local-sparsity counting construction at a different cutoff. This is additional relevant context, not a reason to conceal the earlier method.

## Lean decomposition and remaining gates

* MO20135Counting.lean: finite family bound for m-subsets meeting W in at least r elements. Authoring agent target_scout.
* MO20135Bounds.lean: binomial upper estimates and fixed-edge containment estimate, followed by the local-density bound. Authoring agent prize_scout.
* MO20135Asymptotics.lean: for every t, a fixed d gives eventually 2*n^(t*n)<=binom(binom(n,2),dn). Authoring agent runtime_audit.
* Root: faithful graph-class statement, edge-set correspondence, hereditary property, factorial upper bound, finite union bound, inverse cutoff, integration.

These are components of one full target, not separately solved problems. No component is called kernel-checked until the exact source compiles and its axiom audit is recorded. After integration: unmodified lint/checker, exact source fidelity and independent review, refreshed upstream/PR/claim audit, durable publication intent, clean batch submission, exact-head upstream checks and actual upstream merge. The existing statement-only PR is not a prerequisite for our different full statement. Current batch rules may allow a statement and its own proof together, with delayed credit; re-read the current client and checker before using that route.
