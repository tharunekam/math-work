# Triangular output indices of the adjacent-digit map

Write T(j)=j(j+1)/2 and D for the decimal adjacent-absolute-difference map.
Let B(J) count those j≤J for which D(m)=T(j) for at least one nonnegative integer m.
There is an absolute constant C such that, for J≥2,

    B(J) ≤ C J^log10(8952455/1000000).

The exponent is approximately 0.95194215. In particular, the possible triangular output
indices have natural density zero. The input m is unrestricted here. This bounds distinct
output indices of A087597 as a consequence. A single output can have several triangular
preimages, and an infinite set can have density zero, so the original infinitude question
remains open.

## Proof

After reading a difference word, store the set S of all possible last input digits,
starting with {0,...,9}. Digit d sends S to the union of S+d and S−d intersected with
{0,...,9}. This exactly characterizes the possible next digits by induction.
Allowing a leading zero in an input can only enlarge the language needed for an upper
bound. Deleting leading zeros from the output leaves a valid word: every contiguous
subword of a possible difference word is itself possible. The initial digit set is
symmetric about 4.5 and the transitions preserve this property. There are at most
31 nonempty sets, corresponding to the nonempty subsets of five mirror pairs.

Let A(S,T) be the number of digits mapping S to the nonempty state T. With 1 the
all-ones column vector, A^h 1 at the initial state counts the accepted words of length h.
The companion program uses integers only to build the reachable states and the positive
vector v=A^44 1. It verifies entry by entry that A v ≤ (8952455/1000000) v. For an
independent check it enumerates all physical paths up to four differences. Induction
using nonnegativity, starting from 1 ≤ v/min(v), bounds every word count at length h
by (v(initial)/min(v)) times (8952455/1000000)^h. The rational inequalities can be
replayed without a numerical eigensolver.

For h≥1 and 10^h ≤ j < 10^(h+1), the number T(j) has one of 2h, 2h+1, or 2h+2 digits.
For each such length L and its leading h-digit word, T(j) lies in one integer interval
of length 10^(L−h) ≤ 10^(h+2). The triangular numbers in this index range are separated
by at least 10^h. Thus at most 101 indices can occur per prefix and length. If T(j) is
an output, its leading h digits form an accepted word. Multiplying the word-count
bound by 303 and summing the resulting geometric progression over complete and partial
index decades proves the inequality.

## A constructive supply of possible outputs

Every decimal word with digits in {0,1,2,3,4,5} occurs as an output word. Start with
input digit 5. At any digit x one of x and 9−x is at least 5. Each requested step of size
at most 5 therefore has a legal direction. The leading input digit is positive.

Consequently, suppose E is a nonempty finite set of positive exponents, all unordered
pair sums e+f (allowing e=f) are distinct, and none lies in E. For
S=Σ_{e∈E}10^e the number T(2S)=2S²+S has digits 1 at E, 2 at diagonal sums,
4 at off-diagonal sums, and zeros elsewhere. All of these are possible outputs, with
explicit preimage words found by the preceding walk.

Quantitatively choose an odd prime p and take b_i=2pi+(i² mod p) for 0≤i<p.
These have distinct unordered pair sums: quotient by 2p fixes i+j since the two
remainders total less than 2p; reduction modulo p then fixes i²+j² and hence ij.
Their sum and product identify the unordered pair in the field, and 0≤i,j<p fixes
the representatives. Put e_i=2p²+b_i. All e_i are in [2p²,4p²), and all their sums
are at least 4p². Every nonempty subset of these p exponents produces a distinct
index j=2S<10^(4p²), so B(10^(4p²))≥2^p−1. This uses the classical Erdős–Turán
Sidon construction also used in W53's modular-lift records. Here the explicitly
triangular number is the output. Constructing triangular preimages of unboundedly
many such outputs remains a separate mathematical obligation.
