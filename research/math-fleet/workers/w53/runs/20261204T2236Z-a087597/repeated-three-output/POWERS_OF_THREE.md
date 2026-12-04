# All reduced denominators 3^e with e at least two

Fix e≥2, u a positive integer coprime to three, and v an integer. For all sufficiently large positive k for which j=(u·10^k+v)/3^e is integral, the triangular number T(j) is outside the image of the canonical decimal adjacent-difference map D on all natural numbers. Integrality of j is required only at the tested exponents. For e≥3, the admissible exponents can be a proper residue class.

**Proof.** Let M=3^(2e), X=10^k, and γ=u²/(2M). The quotient T(j)/X² tends to γ, and 10γ=5u²/M. Its repeating fractional digits are obtained by iterating multiplication by ten on the remainder 5u² modulo M. If a remainder r occurs, the next three digits are floor(1000r/M), padded to length three.

The powers of ten modulo M are exactly all residue classes 1 modulo nine. In fact v₃(10−1)=2. If a−1=3^h t with h≥2 and 3 not dividing t, then a²+a+1=3+3(a−1)+(a−1)² has valuation one, so v₃(a³−1)=h+1. It follows that 10^(3^(2e−2)) is 1 modulo M, whereas its cube root 10^(3^(2e−3)) is not 1 modulo M. Hence the multiplicative order is precisely 3^(2e−2)=M/9. Every power is 1 modulo nine, and this accounts for all M/9 such residues. Consequently the long-division orbit visits every remainder congruent to c=5u² modulo nine, where c is 2,5 or 8.

The case e=2 is proved by the three periodic-word checks in AFFINE_NINTHS.md. For e≥5, M≥59049, so the interval [839M/1000,840M/1000) has length greater than nine and contains a remainder in each of the three residue classes. Each orbit therefore contains the forbidden substring 839.

For the remaining two exponents the next table gives an actual visited remainder followed by its three-digit prefix. The residue columns are modulo nine.

| M | c=2 | c=5 | c=8 |
|---|---|---|---|
| 729 | 605 gives 829 | 473 gives 648 | 539 gives 739 |
| 6561 | 5510 gives 839 | 4253 gives 648 | 5507 gives 839 |

For completeness, the following digit walks certify impossibility of these substrings. Start with all digits; after seeing each difference z retain exactly those digits y which are z away from a surviving digit. Each string in a cell lists all surviving digits.

| Substring | After one step | After two | After three |
|---|---|---|---|
| 829 | 0189 | 2367 | ∅ |
| 648 | 01236789 | 234567 | ∅ |
| 739 | 012789 | 3456 | ∅ |
| 839 | 0189 | 3456 | ∅ |

Thus γ has a finite significant-digit prefix containing an impossible substring. Since its decimal expansion does not terminate, this prefix persists under all sufficiently small real perturbations, after a fixed power of ten is used to normalize the leading digit. The significant digits of T(j) therefore contain the same substring for all sufficiently large admissible k. Leading zero differences, if present in an inverse word, have no effect on an interior substring. This completes the proof.

**A constructive family left open.** For j=2(X−1)/3, the output is Q=T(j)=(2X²−X−1)/9. Its decimal word has exactly k twos followed by k ones: concatenating these two runs gives 2X(X−1)/9+(X−1)/9. This word always has an ordinary digit preimage. For example start the inverse at digit four, alternate between four and six for k differences of two, then alternate between the last digit and its successor for k differences of one. Both kinds of differences also admit branching; the legal walk 2,4,6,4,2 already shows why a long run of twos need not force a two-cycle. At k=1 the triangular preimage 465=T(30) satisfies D(465)=21=T(6). The remaining obligation is to obtain triangular preimages for infinitely many distinct k, potentially with choices of inverse signs and leading equal digits depending on k. This proof supplies no such family.
