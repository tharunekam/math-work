# The one-black ring at its first wrap

Start Rule 30 on the integer line with one black cell at the origin. Start the same rule on a ring of n sites with one marked black cell. All observations below refer to that marked site.

The two evolutions agree through time n−1. At time n they agree exactly when the n earlier cells on the inward diagonal from the east are all white. That test can be read entirely on the same ring, at positions −1−t modulo n and times 0≤t<n. Every odd n yields opposite bits. More generally, agreement requires divisibility by 8, and circumference 8 does give agreement.

The proof separates the two endpoints of the radius-n light cone. Flipping its western endpoint always changes the apex, while a change at the eastern endpoint propagates only through white cells on its unique inward path. On the exceptional ray, the adjacent column update is an XOR sum. This gives an exact integer prefix identity and a signed statistic whose two lifts cancel at each even right-front period record. The single-seed center-column density and the diagonal average remain open.

The original nine comparison modules contain 34 axiom audits. The manifest lists the 24-module transitive closure and the expected 74 audit lines. From a checkout with the pinned Lean 4.33.1 executable on PATH, run `python3 research/lefttosolve/rule30/first-wrap/check.py`. To save every command and its stdout, add `--receipt proof-receipt.json`. No external software packages are needed for these modules.

The whole-circumference computational scan and the separate full-catalogue adapter are tracked on the W383 worker branch. This package uses the generic Rule 30 evolution law and identifies the precise singleton initial condition.

## The finite correction bound

For every positive circumference n, agreement at the first wrap requires n ≡ 0 or 8 (mod 8192). The infinite-line origin bit is the opposite of the marked ring bit at every other circumference. Circumference eight realizes the second class. For a prefix of length N, the absolute value of the sum of the two signed discrepancies is at most twice the number of integers in these two classes in [0,N). In particular a prefix of length 8192q has error at most 4q. This leaves open the limiting average of each sequence.

The proof checks 34 periodic right-front columns. In half-size coordinates m = n/2, the first 17 odd-column tests leave only phases 0 and 4 modulo 4096. Each listed column is a binary word describing all 4096 phases. The Lean kernel checks the initial row, the entire cyclic update, the joint test mask, and every smaller half-size with its exact number of tests. A symbolic induction ties this period certificate to the singleton line at every time.

## Joint samples at dyadic return records

Let eᵣ be the least right-front site at which the singleton row differs from its initial value after 2ʳ steps. Every eᵣ exists. Below eᵣ the entire prefix repeats with that lag; at eᵣ the bit complements at every phase. Sampling the first r record columns with independently specified delays, each allowed to depend on the preceding phase modulo 2ʲ, realizes every r-bit pattern at exactly one phase below 2ʳ. This is a joint finite distribution on the actual singleton orbit. The signed gates at even records have average squared cumulative sum at most r over the period; odd records contribute zero to this statistic.

Let h be the number of odd sites among the first r records, P = 2ʳ, and C = 2^(r−h). The number of genuine corrections among half-sizes in [P,2P) is at most C. In every prefix of N half-sizes it is at most P + (⌊N/P⌋+1)C. If the number of odd records is unbounded, the corrections have density zero, and signed balance of the raw ring diagonal is equivalent to signed balance of the true center. Both the unbounded-odd-record premise and the raw-ring balance are open in this package. The unconditional bound modulo 8192 uses neither premise.

Two half-size phases, zero and four, pass every fixed finite collection of odd tests when lifted to their corresponding dyadic arithmetic progressions. Consequently fixed-depth tests alone cannot isolate the full diagonal. The distinct bijection in TriangularSampling concerns arbitrary right-bounded initial words; the joint-period result above uses the actual singleton instead.

The dyadic records are the period-doubling sites studied in Eric Rowland, *Local Nested Structure in Rule 30*. The public source identifies the record definition and numerical examples. <https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf>

## A stronger finite first-wrap bound

Agreement at any positive circumference n now requires n ≡ 0 or 8 modulo 524,288. At n=8 agreement occurs. Thus at most one in 262,144 positive circumferences can agree in upper natural density. Over any prefix consisting of q whole periods, the signed discrepancy of the line plus that of the raw ring has absolute value at most 4q. The actual value of the limiting center density remains open.

The certificate follows 48 right-front columns for 262,144 updates. It splits the period into 64 blocks of 4,096 ticks. The kernel checks each next block state and the witnessed odd-ray failures for both previously admissible offsets in each positive block. State one returns at the last boundary. The finite left-looking spatial recurrence makes that return valid at all future periods. The eight proof pages can be compiled independently after the shared data module.

## A two-ray restriction at even Rule 30 records

Let C(n) be the origin bit at time n in singleton Rule 30 on the line, and R(n) the corresponding marked bit on the n-site ring. Write A(m) for C(2m)=R(2m), with m positive. If b_j(t) is the singleton bit at site t−j, then A(m) requires b_(2i+1)(m+i)=0 for every 0≤i<m. These tests describe the true first-wrap equality.

At lag P=2^r, let e be the least right-front index with b_e(P)≠b_e(0). At every temporal phase, column e complements across lag P and all earlier columns agree across that lag. For an even record e=2i and a fixed nonnegative separation d, put t=m+i and take parities in the following two length-d windows.

* Q(m) is the parity of b_e(s) OR b_(e−1)(s) for t≤s<t+d.
* H(m) is the parity of the white cells in column e−1 in the same window.

The actual update of column e+1 gives Q(m)=b_(e+1)(t) XOR b_(e+1)(t+d). Consequently A(m) and A(m+d) imply Q(m)=0 when m>i. The record flip gives the second identity Q(m+P)=Q(m) XOR H(m), since complementing a bit in an OR changes the output exactly when the other input is white. H(m+P)=H(m) depends only on the old phase. In particular if A holds at all four half-sizes m, m+d, m+P, m+P+d, then H(m)=0. PairedRecords.lean proves these identities and their implication for the genuine ring. 

For the cumulative count, an odd record is always active, with its tested bit as the gate. An even record is active exactly when H(m)=1, with Q(m) as its gate. The two lifts of an old phase have the same activity. Their gates differ exactly when active. Start each phase with weight one. A zero gate doubles its phase's weight at an active observation, and a one gate sets it to zero. An inactive observation preserves the weight. The two child weights sum to twice the old weight. Thus the total at rank r is exactly 2^r, and at most 2^(r−h) of its phases can clear h active tests, for 0≤h≤r. On m in [2^r,2^(r+1)), each true pair A(m), A(m+d) clears all its active gates. Activity can vary by phase and by lag. This supplies finite constraints even if all future record indices were even. It gives no unconditional lower bound on the number of active tests seen by true pairs.

A purely local prohibition on recurrent parallel white rays cannot justify such a lower bound. On an eight-site ring, the west-moving update u'_j=u_(j−2) XOR (u_(j−1) OR u_j) has a five-tick cycle through mask 0x1c with a permanently white residue. Tiling that ring gives protected parallels at arbitrarily large power-of-two separations. This example concerns a spatially periodic orbit with a different initial row. The single-seed origin frequency remains open.

The frequency transfer in PairLags.lean is finite. In a prefix of length N≥4k, if each of the first 2k positive-lag pair counts is at most N/(8k²), the number of marked sites is at most N/k for k>0. The pair counts use the full forward lag at every starting site below N. Determining such counts for the true first-wrap corrections is an outstanding asymptotic problem.

## Paired first-wrap agreements

At half-size separation four, every true pair produces a binary word with black cells separated by two or three ticks. The resulting finite count bounds how often paired agreements can occur in terms of the observed record positions. A two-track reverse recurrence supplies a finite necessary condition for every positive separation. The proofs and their scope are described in [CORRIDOR-RANK.md](CORRIDOR-RANK.md).

## A 2,097,152-step certificate and recurring disagreement intervals

The kernel follows 54 right-front columns for 512 blocks of 4,096 ticks. Each next block state and both candidate offsets are checked. Only half-sizes 0 or 4 modulo 2,097,152 can agree, so positive circumferences that agree have upper density at most 1/2,097,152. Across b complete circumference periods of length 4,194,304, the signed line sum plus the signed ring sum has absolute value at most 4b.

The predecessor of a singleton prefix is black throughout the prefix. This supplies periodic intervals of disagreements of every finite length. Independently, a single forbidden lag at a finer width halves the previous admissible phase density when that lag is divisible by the coarse period. The required unbounded family of such lags is open.
