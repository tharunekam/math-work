# Exact pair-factor refinement: sixteen higher supports in both parities

Root A154258 remains OPEN. This is an exact modular-cover exclusion, not pointwise primality or a Lean root verdict.

At 9a11982845a87ad78195e6c0f2d1ebe96d53185c, the previous theorem settled 15 higher supports in both parities and 16 in odd parity. Here use the same squarefree exact periods 2D or 6D, spokes V={7,11,13,17,19,23,29,31}, arbitrary singleton and pair groups, arbitrary residues and prime magnitudes, and a disjoint complementary component of at most two. All 28 six-tuples now exclude 16 higher supports in BOTH parities. Seventeen are excluded in 19/28 even and 26/28 odd tuples. These bounds already follow with the earlier rank15 caps, without the later triple-screen improvements.

## Pair prime counts

For a<b in V, let N1=L_ab L_1/(L_a L_b), and N3=(L_3ab L_3/(L_3a L_3b))/N1, with L the Lucas numbers. By the primitive-period and split-characteristic arguments established in the earlier work, every prime of exact period 2mab divides Nm and satisfies p=1 mod 2mab and p=1 or 4 mod 5. Full factorizations of twelve such Nm reduce their combined caps from 102 to 39. The public Lucas factor table https://mersennus.net/fibonacci/lucas.txt was used only as discovery hints; no primality or factorization assertion from it is trusted. The verifier computes each quotient by exact division of linear-recurrence Lucas integers, checks the full prime-power product, and proves every listed factor recursively.

For a prime candidate n, let F be a certified factored divisor of n-1, with distinct prime factors q and a witness a for each q satisfying a^(n-1)=1 mod n and gcd(a^((n-1)/q)-1,n)=1. For every prime divisor r of n, the multiplicative order forces F|r-1. Independently let G be a certified factored divisor of n+1; with fixed P,Q, require gcd(2Q(P^2-4Q),n)=1, U_(n+1)=0 mod n, and gcd(U_((n+1)/q),n)=1 for every prime q|G. The distinct characteristic roots are nonzero over F_(r^2), and the Lucas U identity forces the order of their ratio to divide n+1 and be a multiple of G. Frobenius fixes both roots or interchanges them, so G divides r-1 or r+1. Thus in the mixed case every prime r|n satisfies r=1 mod F and r=+/-1 mod G. The least integers >1 in both residue classes are checked to exceed sqrt(n) by exact integer squares. The one-sided cases use F^2>n or (G-1)^2>n. This proves primality by contradiction to a least prime divisor <=sqrt(n). Small nodes <=10^10 use complete trial division. The independent verifier evaluates U via repeated squaring in (Z/nZ)[X]/(X^2-PX+Q), rather than the discovery's matrix recurrence. No probable-prime test enters the certificate.

Rows in compact.json: (11,13,3) 5->3; (13,17,1) 4->2; (13,17,3) 8->3; (17,19,1) 6->2; (11,23,3) 10->6; (13,23,3) 11->2; (17,23,1) 8->3; (11,29,3) 12->3; (13,29,1) 7->2; (19,29,1) 11->4; (11,31,1) 8->4; (19,31,1) 12->5.

## Exact conditioned census

Use the previous two-phase singleton-loss and Shearer reduction, including all complementary-triple terms. Each induced support family on at most four vertices has normalized cap sum <1, and all complements of pair/higher events have <=4 vertices; hence adding events cannot increase the signed polynomial. The signed polynomial lower bound is valid when positive and trivially when nonpositive. The pair polynomial includes 45 disjoint pair intersections and 15 triple matchings. The only disjoint higher supports on six coordinates are complementary triples; their two-event blocks have decreasing marginals (checked 0<=c2-c1<=c1). Sorting all 42 marginals therefore computes the exact maximum cost for each cardinality. Endpoint enumeration is sufficient by separate affinity in each phase-allocation variable. Independent replay uses the coordinate recurrence, reversed pair bit ordering, a separate complementary product formula, and partition selection; agrees exactly at k=15,16,17,18 for all 562 singleton allocations and 18,415,616 pair endpoints.

Parity even: minima k=15 1464424/40487829, k=16 218095/40487829, k=17 -680781/26991886. Nine tuples remain unresolved at 17. Parity odd: k=15 4729047/85210630, k=16 2188389/85210630, k=17 -174168/42605315. Only {7,13,17,23,29,31} and {7,17,19,23,29,31} remain unresolved at 17. These negative sufficient bounds are not counterexamples.

## Reproduction

Copy rank15.py, rank_inputs.py, rank_inputs.json, screen_rank_4_5.cpp, complete_pair_certs.json from ../fifteen-refinement (source c82f07160c72a222af676e97a1fafd12e7f17b56). If screen_rank_4_5.txt is missing, compile and run both modes per ../fifteen-refinement/rebuild.sh; check SHA256 166ffcf914f46e360774d568c48e00270cc086a6961dc566399c80d9e3744572. Run python exact_pair_verify.py (12 complete quotients, 163 prime nodes, 59 large nodes), then python pair_refined_exact.py 0 and 1. Run python independent_pair_exact.py 0 for intervals 0 7, 7 14, 14 21, 21 28 and parity 1 for intervals 0 14, 14 28. Source SHA256 and exact result hashes below. Raw full JSON regeneration is supported; older overlap raw JSON job 47603837485 regenerated all five checksums and uploaded artifact 15976412423, then stopped on obsolete generation-three guard; the live guard was corrected by concurrent owner in 3acf3fb93584a671861f55e43b05998b9338b45f, run 47625664773 queued. No duplicate repair.

SHA256:
260e3af51971dd0d52d9db0565801bcdfecc45c897e9764c013a280390d6bf1c exact_pair_verify.py
c17fe749f0bcaaf37af726c178280952dec2daeadbf25cde78a91b961db335b7 compact.json
9e9932f1f806650fe56cf2ad4dd452b1c12c11af3920d978ad8b6fe207c7d0ec pair_refined_exact.py
7e2b3c699341e3384ec9eddef05edb419f88e2b213d1bfb6cbe47ca787b21474 independent_pair_exact.py
abcac0e91a2f12a92b1e37f149f997f76d9f4e56296946d465b608a9802d2f4b rank_new.py
975872d23fb4894c48a9b576deceb27863507bbb14392e07ef74a4f7a3e7003b pair_refined_exact_receipt_0.json
9651c2c595f64eeaf4021b6891edd1bb7f9022198518c1a3487d4d5eb327a7fc pair_refined_exact_receipt_1.json

The next precise step is combine these pair caps with the already proven triple refinements, or further exact split-factor budgets on the unresolved 17-support tuples. No change to the 2 million Lean/3 trillion numerical prefix. No root submission.
