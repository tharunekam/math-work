# The unrestricted exponent progression below 100 billion

For every positive integer $s<10^{11}$ with $161280 ∣ s+1$, at least one of the following holds.

* One of $2s+1$ and $2s+3$ is composite.
* With $X=4^s$, one of the thirty integers $2X-1$, $4X-3$, and $1+2^{j-2}(4X-1)$ for $3≤j≤30$ has a proper prime divisor at most 739.

This numerical implication includes composite values of $s$. In a supplier argument that requires both exponents and all thirty forms to be prime, it forces $s≥10^{11}$ once the progression has been established. The earlier [thirty-form calculation](FINITE-SUPPLIER-PATHS.md) explains the source of these forms.

The arithmetic progression has 620,039 entries in the stated range. Both exponents are prime in 18,282 cases. The attached raw table contains a verified divisor for each of those cases and uses 36 distinct primes. Its 768,799 bytes have SHA-256 digest `1622fbae9eb25318ec6296b5d9354b16349f819380eeab21ceed950ae56b7f0a`. Form 14 at $s=16{,}324{,}439{,}039$ uses the largest recorded prime, 739.

The Python generator sieves the two linear progressions in the index $i=(s+1)/161280$. It recovers possible divisors via the residues of $4^{161280i}$. The independent C++ replay directly trial-divides the two candidate exponents at every index, verifies every table row in order and evaluates its original form modulo the stated divisor by repeated squaring. Both programs were run on December 5, 2026.

```sh
python3 verify_odd_support_progression.py --rows regenerated.tsv
cmp regenerated.tsv odd-support-progression-factors.tsv
c++ -std=c++17 -O3 -Wall -Wextra -Werror replay_odd_support_progression.cpp -o replay-odd-support
./replay-odd-support odd-support-progression-factors.tsv
```
