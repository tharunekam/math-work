# Full state periods through 150

On each input parity, a prime-residue cover must contain a prime with full Fibonacci state period greater than 150. All 97 odd primes having period at most 150 are included. This statement concerns full covering progressions.

For each removable group, preserve all outside primes by taking L to be the lcm of 6 and their exact state periods. At a fixed surviving pair, independently change both indices by multiples of L. For a group prime with period T this visits all pairs in the two original index classes modulo g = gcd(T,L), with the same multiplicity over a common period. Enumerating the Fibonacci residues on each class gives the greatest possible proportion on which a chosen shift residue can occur. When 3 divides g only the index-class pairs compatible with the fixed input parity need be considered. The sum of those upper bounds is strictly below one in every recorded deletion. At least one lifted point therefore survives each entire deleted group whenever the outside primes can be avoided. Repeat in reverse order starting from the final core.

The even side removes 65 primes in 20 groups and the odd side removes 76 in 21 groups. The independent Python replay recomputes every state's first return, verifies completeness from the integer Fibonacci gcds and recomputes all 141 maximal fiber bounds. The exact finite search then excludes a cover on 24,576 distinct admissible pairs using 66 nodes for the even core of 32 primes and six nodes for the odd core of 21 primes. The recorded null answers are finite covering exclusions.

```sh
node fiber-cover.js 150 0 > even-local.json
node fiber-cover.js 150 1 > odd-local.json
cmp even-local.json 150-even.json
cmp odd-local.json 150-odd.json
python3 audit-fibers.py 150-even.json
python3 audit-fibers.py 150-odd.json
```
