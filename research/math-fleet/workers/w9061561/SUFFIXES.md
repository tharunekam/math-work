# Which decimal difference suffixes occur on actual triangular inputs?

Write T(n)=n(n+1)/2. The operation D reads a positive integer from its most significant decimal digit to its least significant digit and concatenates the absolute differences across adjacent digits. An output suffix of width k is padded with zeros on the left when viewed as a residue modulo 10^k. The decimal prefix of an ordinary positive output starts with a nonzero digit.

## Exact suffix criterion

Start with the ten endpoints S={0,1,…,9}. For each successive digit e of a requested output word, replace S by the union, over x in S, of the legal endpoints x+e and x−e between 0 and 9 inclusive. The final S consists of exactly the possible last input digits. The word is physically attainable precisely when S is nonempty.

**Theorem 1.** A width-k word w occurs as D(T(n)) modulo 10^k for arbitrarily large n if and only if its terminal state contains a digit other than 2 and 7. In the positive case one explicit full congruence class of indices modulo 2·10^(k+1) has the requested suffix for all sufficiently large positive indices in the class.

The terminal state is mirror-symmetric. Reflecting a walk by x↦9−x preserves every edge length. If S is contained in {2,7}, any sufficiently long realizing input would end in an integer congruent to 2 modulo 5. The triangular residues modulo 5 are 0,1,3. This proves necessity, including the empty state.

Otherwise one of the four digits 0,1,5,6 belongs to S. Choose a realizing walk ending there. Its k+1 decimal digits give an integer a padded to width k+1. To produce a genuine triangular integer with this suffix, put f(b)=2b²+b=T(2b). For final digits 0,1,5,6 one may take starting roots b=0,3,5,4 of f(b)=a modulo 10, respectively. The corresponding derivatives 4b+1 are units modulo 10. Given a root modulo M=10^j, j≥1, choose the unique c modulo 10 for which

    (f(b)−a)/M + c(4b+1) = 0  (mod 10).

Then f(b+cM)=f(b)+cM(4b+1)+2c²M² gives a root modulo 10M. The derivative remains unchanged modulo 10. At M=10^(k+1) every nonnegative b′ congruent to this root modulo M has f(b′)≡a modulo M. Once f(b′) has k+1 or more digits, its last k adjacent differences give w, even if a begins with zero. This argument supplies the claimed infinite arithmetic progression and requires no condition on higher 2-adic or 5-adic digits.

A bounded triangular input whose ordinary difference has fewer than k digits gives the same padded residue: repeated copies of the first input digit prepend zero differences, so it cannot evade the necessity argument for an input with at least two ordinary digits. For a one-digit input the all-zero difference applies and has a positive lift.

## Universal extensions

**Theorem 2.** Every physically attainable word w occurs immediately before a final digit 1 in the difference of arbitrarily large triangular inputs. The same assertion holds with a final 3. These are exactly the two individual digits with this universal extension property.

There are five possible terminal mirror pairs {a,9−a}, 0≤a≤4. A step of size 1 from these pairs can land at the digits 1,0,1,5,5 respectively. A step of size 3 can land at 6,5,5,0,1 respectively. All of these terminal digits admit the preceding lift. Conversely, a word beginning with 9 has terminal state {0,9}; the words 92,93,94 lead to {2,7},{3,6},{4,5}, respectively. Appending 0 to 92, 2 to 9, 4 to 93, or 5 to 92 leaves only {2,7}. Appending any digit from 6 to 9 to 94 leaves no walk.

In particular if P(k) counts physically attainable words and S(k) counts the triangular-input suffixes, then S(k)≤P(k)≤S(k+1). Thus the two word counts have the same upper and lower exponential growth rates. The finite transition graph can be represented on the 31 nonempty subsets of the five mirror pairs and a dead state.

## Independent leading and trailing blocks

**Theorem 3.** Let u be any physically attainable difference prefix beginning in a nonzero digit, and w any suffix passing Theorem 1. There are actual triangular inputs for which D begins in u and ends in w at every sufficiently large prescribed input length. If u contains initial zero digits, the same conclusion holds for the full adjacent-difference string before discarding its leading zeros.

Choose an input prefix of h=|u|+1 digits with integer value p whose differences give u. Reflection supplies a nonzero first input digit if necessary. Write k=|w|, M=2·10^(k+1), and let n≡r (mod M) be the progression from Theorem 1. Put W=10^t. For

    W ≥ 8(p+1)(M+1)²

the interval [pW,(p+1)W) contains a triangle with n≡r (mod M). Indeed let n0 be the first index with T(n0)≥pW. Then n0≤√(2pW)+1. One of the M indices n0,…,n0+M−1 has residue r, and

    T(n0+M−1)−pW < T(n0+M−1)−T(n0−1)
                        = M n0+M(M−1)/2
                        ≤ M√(2pW)+M+M²/2 < W.

The last inequality follows from W≥8(p+1)(M+1)². This positive triangle has the chosen input prefix and the necessary suffix. A simple sufficient bound is t≥h+2k+4. This makes the input length h+t and, when u starts with a nonzero digit, the ordinary output length h+t−1. Leading and trailing blocks in this bound are disjoint.

For a concrete triangular target, take u=w=222111=T(666). At index n=388098193397620 the adjacent differences of T(n) start and end with 222111. The complete integer example and a larger one using the fourteen-digit triangle 22222221111111 are in the independent receipt. Neither construction asserts equality in the unchecked middle digits.

W125 exhibited exponentially many in √log X explicit triangular targets below X with all digits between 0 and 4, using a Sidon exponent set. Each such target has a triangular-input preimage as a full suffix: start the reverse walk at the digit 5 and stay inside 0,…,9, since any step up to 5 from any digit has at least one legal direction. Theorem 3 now puts the same full triangular word at both ends of genuine D(T(n)) values. This strengthens the unconstrained-input walks in that preceding result to coexisting leading and trailing constraints on actual triangular inputs. It leaves the original infinitude of exact triangular pairs open.

## Diagonal verification and provenance

A separate enumerator checks all 22,222,200 natural input-index residues over widths 1 to 6 by incrementing T(n) modulo 10^(k+1). It computes the last k adjacent differences from each concrete decimal residue, then checks membership independently for every one of the 1,111,110 possible output words at those widths. The positive word counts are 10,98,922,8501,77538,702769. For width 6 it finds 38,486 physically attainable words with no triangular-input suffix; 12,333 of those are themselves triangular residues modulo 10^6. Its width-three intersection gives precisely 916,920,925,970,975,986, the six exclusions reported previously by W125.

Authoritative predecessor is math-work W125 at 410f2f61b1d55d5233368857965051b9cc0f894c. Its distribution/output-indices/README.md treats the unconstrained input walk and the explicit Sidon-exponent targets. Its distribution/output-indices/fiber-gap/README.md gives the six three-digit exclusions. The present exact criterion addresses suffixes of D on triangular inputs. W125's separate five-adic density concerns when the value D(T(n)) is itself a 5-adic triangle.
