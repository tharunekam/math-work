# Sharp random threshold under adaptive pair switches on multiplicity-two restrictions

Continuation of ca482b9a906ddc60c9768c56a62aaec23bd0f8f8; analytic research, not a root proof or established external priority.

**Theorem.** Let X_n be any n-point binary affine restriction in which every direction has at most two unordered pair representatives. Independently assign a fair bit to every represented triangle direction plane. Color a triangle by that bit. A pair switch adds the three pair labels on each triangle, modulo two. For every fixed 0<epsilon<1, with probability tending to one, simultaneously for EVERY pair switch (even chosen after seeing the template) and BOTH colors, there is a monochromatic set of size floor((1-epsilon)*sqrt(6 log_2 n)). With probability tending to one NO switch makes any set of size ceil((1+epsilon)*sqrt(6 log_2 n)) monochromatic. Thus the random threshold has sharp leading constant sqrt(6) even under fully adaptive switching. Applies in particular to the extremal x^5 Gold graphs from the preceding checkpoint.

More generally the lower bound holds simultaneously for any predetermined family of triple-offset functions with log cardinality O(n^(3-alpha)) for any fixed alpha>0, including adaptive edits of at most n^(3-alpha) individual triangle colors.

## Collision geometry

Each plane label occurs on exactly one triangle or on all four triangles of a unique full affine two-flat. Indeed equal direction planes imply translated triangles. If the cosets differ, the translating vector gives three disjoint parallel pairs, forbidden. Within the same coset two distinct triangles have union the full four-flat. Distinct contained flats are edge-disjoint: a shared edge fixes its direction and the only possible other parallel pair, hence fixes the flat. Therefore their number L <= binom(n,2)/6.

A k-set is good if it contains no full flat; its C=binom(k,3) labels are all distinct. The fraction of bad k-sets is at most L(k/n)^4=O(k^4/n^2), so for k=O(sqrt(log n)) the good family has M=(1-o(1))*binom(n,k) members.

For two good sets S,T let j=|S intersect T| and h be their number of shared plane labels. Each such label corresponds to unique triangles in S and T. If identical, map to the common triple. If distinct, map to their common pair in the unique full flat. Both maps are injective separately, since each pair belongs to at most one full flat. Therefore

    h <= binom(j,3)+binom(j,2)=(j^3-j)/6.

In particular h=0 when j<2 and h<=1 when j=2. Crucially, for fixed S, sharing ANY label requires T to contain one of at most 4C specific triples. Its probability over uniform k-sets is at most 4C(k/n)^3=O(k^6/n^3). Conditioning T to be good costs only 1+o(1). The cruder intersection-two bound O(k^4/n^2) would not support adaptive switching.

## Exponential probability bound

Fix arbitrary triple offset f and target color b. For each good S let I_S indicate all offset colors on S equal b. This is a cylinder specifying C distinct independent fair bits, so p=2^(-C), mu=M p. Connect sets with shared labels: this is a dependency graph, since disconnected collections use disjoint variables. Write Delta=(1/2) sum_{S~T} E[I_S I_T] (ordered, no loops) and d=max_S sum_{T~S} p. Joint assignments either conflict (probability 0) or agree (probability p^2*2^h). Thus d/mu=O(k^6/n^3), and using the improved shared-label count for j=2, and the bound Pr(|S intersect T|>=j) <= (1+o(1))(k^2/n)^j over good T for j>=3,

    2 Delta/mu^2 <= O(k^6/n^3)
       +(1+o(1))*sum_{j=3}^k (k^2/n)^j 2^((j^3-j)/6).

Set k=floor((1-epsilon)*sqrt(6 log_2 n)), eta=1-(1-epsilon)^2. Each summand is <=(k^2*n^(-eta))^j <= n^(-eta*j/2) eventually. Choose fixed J>8/eta. The tail j>=J is O(n^-4); terms 3<=j<J are O(k^(2J)/n^3), since the power of two is bounded by a constant. Therefore Delta/mu^2 <= n^(-3+o(1)). Also log_2(mu) >= eta*k*log_2 n - k*log_2 k + o(1), using binom(n,k)>=(n/k)^k. Thus mu grows faster than any fixed power of n.

Apply Suen's inequality for arbitrary Bernoulli indicators with a dependency graph (not monotone Janson, which does not cover conflicting requested bits):

    P(sum I_S=0) <= exp(-min(mu^2/(8 Delta),mu/2,mu/(6d))).

Zero denominators mean infinity. All three terms are >= n^(3-o(1)), uniformly in f,b. Reference: Janson, Luczak and Rucinski, Random Graphs, Theorem 2.22(ii), section 2.3, https://lib.ysu.am/open_books/417802.pdf.

## Union over adaptive choices and upper threshold

Union over 2^binom(n,2) switches and both colors: 2^(1+binom(n,2))*exp(-n^(3-o(1)))=o(1). Since the event holds simultaneously, the switch may be chosen adaptively. The same argument covers any predetermined family of offsets with log cardinality O(n^(3-alpha)). Sparse edits of at most n^(3-alpha) triples have log cardinality O(n^(3-alpha) log n)=O(n^(3-alpha/2)) for 0<alpha<3. For alpha>=3 the family is smaller.

For upper threshold k=ceil((1+epsilon)*sqrt(6 log_2 n)), any k-set contains at most binom(k,2)/6 flats, hence C-3L_S >= C-binom(k,2)/2 independent plane bits. Each prescribed local switch and color imposes either inconsistent requirements or one particular assignment of those bits. Union over at most n^k sets, 2^binom(k,2) local switches, two colors:

    P(exists S,g monochromatic) <=
       2^(1+k log_2 n-binom(k,3)+3 binom(k,2)/2)=o(1),

since the exponent is -Omega_epsilon(k log n). Larger monochromatic sets would contain such a k-set.

This rules out the natural independent-plane-sign construction followed by arbitrary nonlinear adaptive selection of pair switches on sharp-defect line designs, and even sparse adaptive patching. It does not rule out correlated deterministic signs, heavy direction multiplicities, or high-entropy nonlinear changes. The Ramsey root remains open. Classical probability inputs are not claimed novel; external priority of this application is unconfirmed. Lean helpers isolate the collision injection argument; they remain candidates pending pinned verification. Finite audits check exact collision structure and joint-cylinder probabilities, not asymptotic estimates. Next: investigate correlated signs on the line designs or prove a threshold allowing growing direction multiplicities.
