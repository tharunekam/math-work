# Counting the decimal suffixes of digit-differences of triangular numbers

Write T(n)=n(n+1)/2 and let D take unsigned differences of consecutive decimal digits. Let S(k) be the number of different residues D(T(n)) modulo 10^k over all nonnegative n. Leading zeros are retained when representing a residue by a k-letter word. The first values, starting at k=0, are 1, 10, 98, 922, 8501, 77538 and 702769.

**Theorem.** The generating function of S is the reduced rational function P(z)/Q(z) with degree-27 numerator and degree-28 denominator in `recurrence.json`. The coefficients are listed in ascending order and Q(0)=1. There exist c>0 and an algebraic number ρ such that S(k)/ρ^k tends to c. Exact integer comparisons give

    8.952454197616700 < ρ < 8.952454197616701.

Thus attainable residues have proportion asymptotic to c(ρ/10)^k. The closure of the set of all D(T(n)) in the decimal completion has Hausdorff and box-counting dimension log₁₀(ρ), approximately 0.9519421077601. Its Hausdorff measure at that dimension is positive and finite.

## Recognizing a suffix

Read a word from its most significant digit. An input digit walk begins at any digit from 0 through 9. For each output digit d, take all permitted moves of distance d that stay between 0 and 9. Reflection i ↦ 9−i preserves every step. Compress the possible endpoints to a five-bit mask using the pairs {0,9}, {1,8}, {2,7}, {3,6}, {4,5}. The initial mask is 31. Empty masks reject. A nonempty final mask accepts precisely when it contains a pair other than {2,7}.

Here is the arithmetic justification. No triangular integer ends in 2 or 7, since the triangular residues modulo 5 are 0, 1 and 3. Each other mirror pair has a representative in {0,1,5,6}. Given a walk ending in one of these digits, let a denote its entire k+1 digit input suffix. The polynomial f(b)=T(2b)=2b²+b has roots of f(b)=a modulo 10 at b=0,3,5,4 for final digits 0,1,5,6 respectively. Each derivative 4b+1 is a unit modulo 10. At precision i≥1, the identity

    f(b+t·10^i) = f(b) + (4b+1)t·10^i + 2t²·10^(2i)

chooses the next digit t modulo 10 uniquely. Lift through precision k+1. Every sufficiently large nonnegative b in the resulting residue class gives an actual triangle with suffix a, hence the specified difference suffix. Conversely any actual input gives such a walk. For a short input clear the missing leading differences by repeating its leading digit. The case T(0)=0 gives the zero word. This argument permits unbounded input indices for every accepted suffix.

## Exact transfer calculation

Use one state for each nonempty mask. For s,t in {1,…,31}, M(s,t) counts digits sending s to t. The vector b is 1 on accepting masks and 0 elsewhere. Then S(k)=(M^k b)(31). All 31 states communicate and every state has a loop labeled zero. The matrix is primitive. The Perron–Frobenius theorem now gives the claimed asymptotic. For the interval above, take v=M^120 b. Its entries are positive and the two stated rational bounds bound (Mv)(s)/v(s) strictly on each of the 31 coordinates. Multiplying through by the positive left Perron vector establishes the strict bounds for ρ.

To check the rational identity, write Q(z)=∑qᵢzⁱ and compute u=∑q₂₈₋ᵢ Mⁱb. The integer check gives Mu=u and u(31)=0. This proves the scalar recurrence at every subsequent index. The 28 initial coefficients give the stated numerator. The 28×28 Hankel determinant of S(i+j), 0≤i,j<28, is 328504 modulo the prime 1000003. Thus no shorter scalar recurrence beginning at index zero is possible. Since deg(P)<deg(Q), any common factor would give such a shorter recurrence; the fraction is reduced.

## Dimension of the closure

Use the decimal ultrametric d(x,y)=10^(−v), where v is the largest exponent for which x≡y modulo 10^v. In the completion let E be the closure of {D(T(n)): n≥0}. Its nonempty cylinders at depth k are exactly the S(k) residues above. Their diameters are at most 10^(−k), giving the box dimension and the finite Hausdorff-measure upper bound at the stated dimension.

Let R(j)=(M^j 1)(31). This counts physically possible length-j digit walks when the final triangularity condition is dropped. Primitivity gives R(j)≤Cρ^j and S(j)≥c₀ρ^j uniformly in j, for positive constants C,c₀. At level L choose one actual point in each nonempty cylinder and assign each chosen point mass 1/S(L). A fixed depth-k cylinder has at most R(L−k) extensions: the L−k digits before its fixed suffix must themselves form a possible difference word. Its mass is at most (C/c₀)ρ^(−k), uniformly for L≥k. Compactness yields a weak limit of these probability measures supported on E. Cylinders are both open and closed, so the same bound holds for the limit measure. Every set of nonzero decimal diameter 10^(−k) lies in a cylinder of that depth. The mass bound forces any cover of E to have total cost bounded below by c₀/C in dimension log₁₀(ρ).

The native arithmetic verifier checks nondegeneracy, the growth interval and small complete digit walks. The independent Lean 4.33.1 kernel replay under `kernel/` proves the transition table, initial row, 28 successive rows, stationary residual, and positive-vector inequalities. The theorem `W9061561.Packed.scalar_recurrence` then proves the recurrence for every natural length by induction, using distributivity and interchange of the two finite sums. No trust in an external matrix solver enters that proof. Run `python3 build_core.py` and then `python3 replay_core.py /absolute/path/to/lean receipt.json` from this directory with the pinned compiler. The separate triangular suffix lift has a Lean source and a tracked kernel run. These results concern all output suffixes of triangular inputs. The registered root additionally requires the entire output to be triangular for infinitely many distinct inputs.

## Simultaneously triangular outputs at every decimal precision

The same dimension and positive finite measure hold after requiring the output itself to be a 10-adic triangle. In fact, every physically possible word w has an ending digit walk for which appending the difference 1 ends in {0,1,5,6}. For an endpoint in {0,9},{1,8},{2,7},{3,6},{4,5}, choose a representative and its neighbor as 0→1, 1→0, 2→1, 6→5, 4→5 respectively. Reflection makes each chosen representative available. The lifting argument above constructs arbitrarily large triangular inputs whose output ends in w1. The output suffix w1 itself ends in 1, so the identical nonsingular lifting argument constructs arbitrarily large triangular output indices independently. The two exact natural numbers agree modulo the entire length of w1.

Consequently at depth k≥1 there are exactly R(k−1) attainable residues ending in 1, and every one is also triangular modulo 10^k. This subfamily has growth rate ρ. In the dimension argument above restrict every level-L point to the cylinder with terminal digit 1; the numerator bound R(L−k) still holds and the denominator becomes R(L−1). This proves positive Hausdorff measure at the same dimension inside that cylinder. Every point y of this closed subfamily is simultaneously 10-adically triangular: lifting f(c)=y from c=3 modulo 10 gives a compatible root at all powers of 10. Taking a convergent subsequence of the even-index triangular inputs also yields a decimal-adic b with D∞(f(b))=y, where D∞ reads adjacent digits of the infinite low-to-high expansion. Thus the full-dimensional set consists of simultaneous decimal-adic solutions. An integral solution requires exact equality in the ordinary nonnegative integers.

## The fraction of locally simultaneous triangular outputs

Let J(k) count distinct D(T(n)) residues modulo 10^k that can also occur as T(j) modulo 10^k. Count each distinct integer residue once. There is a limit of J(k)/S(k). For every k≥178 the following bounds hold:

    0.4630368502047273030 ≤ J(k)/S(k) ≤ 0.4630368502049812849.

In particular this interval also contains the limit. At ten digits there are 4,610,894,796 attainable difference residues, of which 2,129,932,470 are themselves triangular residues.

For any integer y, triangularity modulo 10^k is equivalent to 8y+1 being a square modulo 5^k. Over the 2-power, f(b)=2b²+b lifts from either residue modulo 2 since its derivative is odd. Over the 5-power, 8f(b)+1=(4b+1)² and 4 is a unit. Combine the two roots for b by the Chinese remainder theorem. For a nonzero residue of 8y+1, factor out its exact power of 5. A square exists precisely when the valuation is even and the remaining unit is 1 or 4 modulo 5; any such unit lifts by solving one linear equation per digit. The zero residue is a possible square at that precision.

Fix a suffix precision d. For each starting mask s let L_d(s) count admissible words whose 5-adic square condition is already true at every higher precision. Let U_d(s) also count the still-singular residues 8y+1≡0 mod 5^d. For k≥d, putting w=e₃₁ᵀM^(k−d), we have wL_d ≤ J(k) ≤ wU_d and S(k)=wM^d b. The number of possible singular words at precision d is exactly 2^d before restricting by the decimal language. Perron–Frobenius gives limits for both bounding ratios at each fixed d. Their separation tends to zero with d, since it is at most 2^d times a fixed multiple of ρ^(−d). This proves convergence.

For the numerical bounds take d=18. Multiply each of L_d, U_d and M^d b by M^160. On the 31 positive states the smallest coordinate ratio for the lower vectors and the largest for the upper vectors give uniform bounds after any further nonnegative row multiplication. The calculation uses integer vectors and exact fractions. The reported decimals round the lower endpoint down and upper endpoint up.

The first program lifts only undecided residues, carrying their reverse digit-walk masks. The second reconstructs all possible undecided tails directly from the linear congruence 8y+1≡0 mod 5^(d−1) and reconstructs each word by decimal division. Their 32 pairs of boundary counts agree exactly at d=18. A separate digit-by-digit count at all ten widths through 10 agreed, as did the independent walk over all triangular input indices at the six lower widths.

~~~sh
python3 verify_language.py --output exact-replay.json
python3 joint_density.py --precision 18 --mixing 160 --output joint-density.json
c++ -std=c++17 -O3 -Wall -Wextra -Werror independent_tail.cpp -o independent_tail
./independent_tail > tail-18.txt
c++ -std=c++17 -O3 -Wall -Wextra -Werror joint_counts.cpp -o joint_counts
./joint_counts > joint_counts.csv
python3 verify_joint.py
~~~
