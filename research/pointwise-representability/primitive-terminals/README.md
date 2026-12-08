# Exact intervals in which every feasible primitive offset works

**Formal thresholds.** All three sharp class-zero intervals and all three attained failing endpoints are collected in [one Lean import](../../../lemmas/SunPrimitiveTerminals.lean) with an [independent kernel and axiom receipt](../../../verification/pointwise-representability/primitive-terminals.json). The winning class also has [formal endpoint families](../../../lemmas/SunOptimalEndpoints.lean) and a [complete stock Lean proof](compact-winning-window/README.md) with an [independent replay receipt](compact-winning-window/receipt.json) for every feasible gap below 14,818 in all three shapes. A [portable integer certificate](winning-certificate/README.md) supplies a second realization. The exhaustive comparison between all input classes is checked by independent integer programs.

Fix n ≡ 7 modulo 8 and M = 3·7·11·19·23·31 = 3,129,357. The [primitive reduction](../../math-fleet/workers/w105/primitive/SevenModEight.lean) gives three possible offsets S = u·9ᵇ + v·25ᵈ, where (u,v) is (1,1), (4,1) or (1,4). A feasible offset satisfies S ≤ n. Write t = n−S for the actual remainder and R = t/k, with k equal to 1 for the pure shape and 2 for either mixed shape. For a specified pair of restricted roots, success means that t is a sum of two natural squares. The two-square criterion makes this equivalent to R being a sum of two squares.

## The sharp bounds for inputs divisible by M

Every feasible offset of the indicated shape succeeds below the displayed threshold. Each endpoint is attained by a failing offset of that shape at some input divisible by M and congruent to 7 modulo 8.

| Offset S | k | First possible failing R | First possible failing t | One choice of (b,d) at equality | Factorization of R |
|---|---:|---:|---:|---:|---|
| 9ᵇ + 25ᵈ | 1 | 6,077 | 6,077 | (80,23) | 59·103 |
| 4·9ᵇ + 25ᵈ | 2 | 2,773 | 5,546 | (352,4) | 47·59 |
| 9ᵇ + 4·25ᵈ | 2 | 8,137 | 16,274 | (128,117) | 79·103 |

The endpoint inputs are S+kR. In each case the displayed primes are distinct and 3 modulo 4. Every smaller remainder in its specified residue class either has an explicit square-sum witness or has no compatible offset modulo a divisor of M. [verify.py](verify.py) performs both direct square enumeration and an independent factorization test for each candidate. For those that fail it tests cyclic power residues, computes a sufficient divisor of M, and checks the endpoint. [Full results](receipt.json)

## The optimal residue class for the actual remainder

For every positive n with n ≡ 7 modulo 8 and n ≡ 1,783,397 modulo M, **every feasible primitive offset with n−S < 14,818 succeeds**. The bound is exact for this class. Among all M residue classes, this is the unique one with a guaranteed interval extending this far.

For a concrete success take the mixed offset S = 9³⁹ + 4·25¹³. The input S+8,698 belongs to the class, and 8,698 = 7²+93². For sharpness take S = 9⁸⁰ + 4·25¹⁰⁸. The input S+14,818 has the same congruences, while 14,818 = 2·31·239 is not a sum of two squares. Increasing d in either example by multiples of 495 preserves both congruences and produces arbitrarily large inputs. A failed offset says nothing about the other pairs at the same input.

### Exhaustive argument

For each shape form the finite set E of offset residues mod M. Enumerating 9ᵇ until its first repeated residue takes 496 entries (the initial 1 and a cycle of length 495). The powers of 25 have period 495 from the start. Each next residue is a function of its predecessor, so the lists are complete for unbounded b and d. The three sets E have respectively 38,709, 39,699 and 39,699 elements.

For an actual remainder t in the pure shape require t ≡ 5 modulo 8. For the mixed shapes require t ≡ 2 modulo 8. For an eligible t that fails the two-square test, the input classes that can have precisely this failed offset are E+t modulo M. Both implications hold. A realized offset puts its input in that translated set. Conversely an offset giving the selected residue yields the actual input n=S+t, which automatically has the required residue modulo 8.

Start with all M classes and remove these translated sets in increasing order of t. At t=14,818 the sole remaining class, 1,783,397, is removed. All earlier removals are genuine failures and every possible failure appears in this order, proving both maximality and uniqueness. The program performs translations by rotating finite bitsets. A separate check on the winning class enumerates the eligible offset residues directly. It finds exactly 64 distinct possible gaps through 14,818 and uses integer factorization to check that only the last fails. The explicit positive and negative endpoints are tested as exact integers. [Reproduce the classification](optimal_class.py) · [Machine receipt](optimal-receipt.json)

These results give sufficient conditions for a fixed input. To obtain a representation using the interval, the input must actually have a feasible offset inside it. The integer classification and the native Lean results on the shared branch have separate verification records.
