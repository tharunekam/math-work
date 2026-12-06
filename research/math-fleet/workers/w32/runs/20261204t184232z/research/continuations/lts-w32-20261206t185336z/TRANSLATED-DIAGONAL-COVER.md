# Translated patch covers and sparse noninjective diagonal blocks

Research only; ordinary proof and same-worker separate arithmetic review. Exact target Erdos661.erdos_661 is not solved.

## 1. Exact count for an arbitrary difference mask

Let D be a finite set of d distinct integer vectors, P the product of distinct odd split primes in one block, and let r_p^2=-1 modulo p. Write L_p(v)=v_x+r_p v_y and R_p(v)=v_x-r_p v_y. Translation t is good if every v in D has some p in the block dividing N(t+v). This is a statement about actual complete mixed differences when D=A_0-B_0, not just a norm envelope.

For J subset D, the number of translations modulo p for which no point of J hits p is (p-|L_p(J)|)(p-|R_p(J)|): the two independent field coordinates of t must avoid the negatives of those projected values. The determinant -2r_p is nonzero. CRT and inclusion-exclusion over the uncovered points therefore give the exact number of good translations modulo P, in two dimensions:

    C(D;B) = sum_{J subset D} (-1)^|J| product_{p in B} (p-|L_p(J)|)(p-|R_p(J)|).

Independent blocks multiply their counts. This formula includes collisions of either projection and does not assume unit coordinates.

## 2. Tight injective blocks and actual scalar palettes

Suppose for every prime in a block both projections on D are injective. A sufficient, not necessary, hypothesis is p>max_{v,w in D} N(v-w), since equality of either projection gives p|N(v-w). One prime hits at most two vectors. The formula above specializes to sum_{j=0}^d (-1)^j binom(d,j) product_p (p-j)^2. It is zero if 2m<d, where m is the number of primes, and positive if 2m>=d (assign distinct vectors to the two independent slots and use CRT). In particular:

* d=2m: every prime hits exactly two, partitioning D into labelled pairs. There are d!/2^m partitions assigned to the m labelled primes and two orientations per pair. Hence C=d!, independent of the sizes of the primes.
* d=2m-1: either one prime hits a singleton, the rest disjoint pairs, or every prime hits two and exactly one vector occurs twice. For singleton prime p, a designated vector can hit in 2(p-d)+1 ways (one matching slot, the other avoiding all d values, or both slots on that vector). Orient and assign the other pairs to get d! times this local count. In the all-pairs case choose the doubled vector and its two distinct primes; choose the remaining d-1 vectors in order, divide by 2^(m-2) for the unordered pairs not containing the doubled vector, and orient each of the m pairs. This gives 4 d! binom(m,2). Thus C=d! [2 sum_p p - 2m^2+m]. For m=1 the repeated case is absent and the formula gives 2p-1.

For disjoint tight even blocks, a complete translation induces a perfect matching M_i of D in each block. If two different vectors have equal *integer* squared norm, their divisibility supports are identical. They must be paired together in every matching. Consequently, with c=|intersection_i M_i| and actual scalar palette K,

    K >= d-c >= d/2.

Every norm fiber has size at most two (use any covering prime), and any size-two fiber is an edge common to all matchings; common edges are not automatically equal norms. In fact K=d minus the number of common edges whose two actual integer norms agree.

The same lower bound ceil(d/2) holds for a single injective block even if it is not tight. If D=A_0-B_0 and both sets have n points then d>=2n-1: use an ordering by a generic real linear functional separating all points of the finite sets and all differences; the chain from smallest A minus largest B to largest A minus smallest B, increasing one index at a time, has 2n-1 different projections. Hence K>=n for balanced translated masks covered by even one injective block. This excludes this subfamily at all physical heights, regardless of how many other blocks are imposed.

For uniform good residue classes at a tight block, the matching is uniform (each unlabelled matching has m! 2^m lifts). Independent CRT blocks have independent matchings. For k such blocks the expected common-edge count is (d/2)/(d-1)^(k-1); condition on the first matching and use the probability 1/(d-1) for each of its edges in every other block. More generally E binom(c,j)=binom(m,j)/[(d-1)(d-3)...(d-2j+1)]^(k-1), by successively fixing j disjoint edges. Inclusion-exclusion yields exact probabilities for no possible norm collision, not a distribution of actual scalar collisions. In particular at least 1-E[c] of complete residue classes force K=d at every lift (Markov). The lower estimate can be negative only as a vacuous bound.

## 3. Actual growing balanced masks with noninjective blocks

For s>=2 choose
    A0={(2i+1,2j-1): 0<=i<s, 0<=j<s+1}
    B0={(2i,2j): 0<=i<s+1, 0<=j<s}.
Then n=s(s+1) each and D=A0-B0 is the full square of odd pairs (x,y) with -2s+1<=x,y<=2s-1, d=4s^2.

Choose any k disjoint blocks of 2s-1 split primes p>4s-2; they may be arbitrarily separated. CRT gives even positive M>4s^2 with M^2=-1 mod every p, and integer U with U=-M*c_p mod p, assigning bijectively the central values c_p=-(2s-2),-(2s-4),...,2s-2 to the primes of each block. The parity and lower bound on M are obtained by lifting modulo 2P. The physical sets are A={(M a_x+U,a_y): a in A0}, B={(M b_x,b_y): b in B0}. Their actual squared cross distances are exactly (Mx+U)^2+y^2 for (x,y) in D. Disjointness follows from odd y. Every block covers every mixed difference: modulo its prime p,
    (Mx+U)^2+y^2 = (U+M(x+y))(U+M(x-y)).
For odd x,y with absolute values between 1 and 2s-1, min(|x+y|,|x-y|)=||x|-|y||<=2s-2. Thus one of the central even labels hits in each block. The primes per block are O(s)=O(sqrt(n)), a strict improvement over the 2s^2 primes per injective block. No fixed prime divides the entire spectrum: there are actual misses; more strongly the spectrum is primitive. Indeed for fixed x, y=1,3 give squared values differing by 8, and every squared value is odd because M and U may both be chosen even (impose U even by lifting modulo 2P). The gcd divides 8 and is odd, hence equals one.

The actual palette is exactly 2s^2. For x distinct, equality of horizontal squares would imply U/M=-(x+x')/2, an integer T with |T|<=2s-1. For all p the assignments then force T+c_p=0 mod p. As |T+c_p|<=4s-3<p, all c_p=-T, impossible for s>=2. For unequal horizontal squares their difference is M(x-x')(M(x+x')+2U), nonzero integer of magnitude at least 2M, larger than the entire variation of y^2. So the 2s distinct horizontal squares each contribute precisely s distinct vertical squares with no overlaps. This palette is linear, not the desired little-o. The construction gives arbitrary many separated blocks, genuinely noninjective local projections, and all balanced mixed pairs, but does not solve the root. The wider family with M>4s^2 even without coverage has at least s^2 distances by at most two equal horizontal squares per x value. The experiments below pick even U as required; general existence chooses both parity lifts.

## 4. Sharp local number of primes in this diagonal-projection family

Divide x+y and x-y by 2 to obtain u,v. Valid index pairs form a graph on integers in [-(2s-1),2s-1]: u,v have opposite parity and |u|+|v|<=2s-1. Axis translation gives one diagonal label per prime; because the diagonal labels have step 2 and 4s-1 possible values, they are distinct mod p>4s-2. For arbitrary vertical translation the two slot labels may differ, but each prime covers at most one u-row and one v-column. There is a matching of 2s-1 undirected edges: for every even e in [-(2s-2),2s-2], pair it with sign(e)*(2s-1-|e|), using positive sign at zero. These odd partners are distinct, each satisfies the edge condition. Taking both directed orientations gives 4s-2 cells with all u-coordinates and all v-coordinates distinct. A prime can cover at most two of those cells. At least 2s-1 primes per block are therefore necessary even for arbitrary translations within this anisotropic index family with M^2=-1 at all its primes. The central-label construction attains the lower bound. This is a local divisor coverage optimum, not a minimum distance theorem for arbitrary planar masks.

## 5. Growing weighted prime mass

For the first block choose the first 2s-1 primes p=1 mod 4 above 4s-2; subsequent blocks begin above eight times the preceding largest prime. By the classical prime number theorem in the fixed progression 1 mod 4, the first block contains all such primes in [4s,s log s] for sufficiently large s: their number is asymptotic to s/2, less than 2s-1. Partial summation from theta_1mod4(t)~t/2 gives sum_{4s<=p<=s log s,p=1 mod4} log(p)/p ~ (1/2) log log s. Indeed the boundary terms stay bounded and the integral of theta(t)/t^2 has relative error tending to zero uniformly for t>=4s. Thus the total weighted prime mass tends to infinity in this exact growing construction, even with separated blocks. This does not supply a small distance palette. The PNT input is ordinary mathematics, not formalized in this run. No uniform physical radius saving below P is proved: that aspect is measured only in finite experiments.

## 6. Executed experiments and review

experiment.js: 25 local counting scopes, 519513 direct local norm tests; 1280 trial CRT translations in 20 tight injective scopes, selected by physical shift norm. All 640 generic trials had K=d, including some shared matching edges; 640 reflection trials had exactly K=d/2. All selected 20 masks have gcd one. diagonal-cover.js: 14 noninjective scopes, 1024 selection trials per scope (512 root choices for M and 512 central-label assignments for U); all 14 complete mixed-pair palettes have K=2s^2. Ratios of max absolute x-coordinate to P range from 0.003330777 to 0.18260682, not a uniform asymptotic claim. At n=272, 31 primes per block, 3 separated blocks give measured total mass 0.918343841 and K=512. The two-block n=272 case has physical ratio 0.035172046. This is no compact-grid improvement. The generic/axis trials select by centered shift size, not by optimizing over arbitrary masks.

review.js, diagonal-review.json, generic-review.json and axis-review.json: independent code using expanded dot-product and split-coordinate factors, separate from the generator, checks 224672 ordered mixed pairs, 561680 block decisions, 16647000 prime decisions (exact totals in receipts), 3196 actual histogram entries, all 34 primitive configurations, 25 injective count comparisons and 12 additional noninjective direct-count scopes, and 45756 index-cell tests for s=2..32. The initial combined audit exceeded the tool-call budget before producing a receipt; the completed separate audits are authoritative. No external human review; no local Lean executable. A separate Lean extension is staged, uncompiled. Existing pinned 486-declaration research checker remains queued and untouched; the clean 468-declaration receipt remains authoritative. Neither this result nor that checker is an official root acceptance.
