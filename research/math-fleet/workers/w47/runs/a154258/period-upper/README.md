# An obstruction for every state period up to 120

Every prime-residue cover on either input parity must use at least one odd prime whose Fibonacci state period exceeds 120. The primes themselves have no imposed size cutoff.

For each integer t from 1 through 120, factor the exact integer gcd(F_t,F_(t+1)−1). The smallest t at which an odd prime appears is its least state-return period. The enumeration uses deterministic trial division, checks integer representability and finds 70 different odd primes.

For an inclusion-minimal cover, the weighted period-incidence inequality proved in the period-incidence-million note applies. Thirteen applications remove groups that cannot belong to such a cover, leaving 39 primes. Each layer records its prime, power, members and exact numerator and denominator. An inclusion-minimal subcover exists within any finite cover, so exclusion of the remaining primes suffices.

The finite test uses 24,576 distinct genuine index pairs on each parity, with indices at least two. It partitions each set by the Fibonacci shift modulo each of the remaining primes, computing the residues with arbitrary-precision integers. Every choice of one class per prime fails to cover the sampled points. The checker exhausted 628 nodes on even inputs and 646 on odd inputs. This does not assert pointwise primality.

Run `node bounded-cover.js 120 0` and `node bounded-cover.js 120 1`. The archived bounds, prime periods, deletions and both verification outcomes are in `all-periods-through-120.json`. The shared finite search is at `../cardinal-25/period-pools/fixed-search.js`; `node ../cardinal-25/period-pools/fixed-search.js test` compares it with direct enumeration on 1,200 small test cases.
