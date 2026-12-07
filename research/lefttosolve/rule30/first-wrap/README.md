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
