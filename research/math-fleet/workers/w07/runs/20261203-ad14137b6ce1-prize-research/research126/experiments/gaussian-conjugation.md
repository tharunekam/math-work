# Boolean conjugation construction in the Gaussian integers

Choose Gaussian integers z_j=a_j+i b_j above pairwise distinct rational primes p_j≡1 (mod 4), with both a_j and b_j positive. For a sign word e write Z_e=∏_j (a_j+i e_j b_j) and A_e=|Re Z_e|. Global negation of e has no effect on A_e. There are exactly 2^{d−1} distinct positive values. Indeed, every Z_e has norm M=∏p_j. Equal absolute real parts force equal absolute imaginary parts as well, thus the two products are associates under sign and conjugation. Unique factorization in ℤ[i] identifies their sign words up to simultaneous negation. A zero coordinate would force the squarefree positive integer M to be a square.

For an unordered pair e,f split the coordinates into the agreeing and differing masks. Let W and U be the signed subproducts of e on the two masks. Then Z_e=WU and Z_f=W conjugate(U). The raw sum of real parts is 2 Re(W)Re(U) and their difference is −2 Im(W)Im(U). Consequently A_e+A_f equals 2|Re(W)Re(U)| if the two real parts have the same sign, and 2|Im(W)Im(U)| otherwise. Choosing absolute values avoids losing half the construction to a positivity restriction.

For increasing d with z_1=2+i and other generators above increasing distinct split primes, this family genuinely escapes bounded polynomial primitive heights. For a fixed choice of all the other coordinates write W=A+iB. One has gcd(A,B)=1, because a common rational prime divisor would force its square to divide the squarefree norm. For the two choices of first sign the real coordinates are |2A±B|. Their gcd divides gcd(4A,2B)≤4, and their sum is 2max(2|A|,|B|)≥sqrt(2) |W|. Thus the primitive height is at least a constant times sqrt(∏_{j>1}p_j). This grows faster than any fixed power of n=2^{d−1}, since p_j≥j+1. This is the height measured by the entire gcd-reduced sum. It does not establish superpolynomial growth of the largest individual prime-power divisor, which is a separate, stronger necessary condition on a successful family.

## A restriction on every sign code

Let C consist of n distinct sign classes. The difference between two classes is a nonzero word D modulo the all-ones word, specifying an unordered pair of complementary nonempty masks U and Uᶜ. Pairs having the same difference form a matching, so their number m_D≤floor(n/2).

For each mask record the signed partial word used, modulo complete reversal of the signs on that mask. If r_D,s_D labels occur on U,Uᶜ, the m_D original unordered pairs inject into the product of these two lists. Indeed, choose sign lifts of both labels and concatenate them to get one endpoint, then flip the signs on one mask to get the other. Reversing either of the chosen lifts only exchanges the endpoints or globally negates sign words. Thus m_D≤r_D s_D and at least 2 sqrt(m_D) partial-product labels occur for this mask partition. Distinct D use disjoint pairs of masks. Summing proves that every n-word code uses at least

    2 binom(n,2) / sqrt(floor(n/2))

formal signed partial products. For distinct split Gaussian generators, different masks give different norms and the labels really do specify different Gaussian integers up to conjugation. Distinct labels can still share their real coordinate, imaginary coordinate, or prime divisors. The estimate rules out compressing the factor pool purely by choosing a sign code, but does not bound its distinct prime divisors.

## Exact finite results

gaussian_cube.py uses the first ten selected split primes, represented by (2,1),(3,2),(4,1),(5,2),(6,1),(5,4),(7,2),(6,5),(8,3),(8,5). It checks every pair against the factorization identity and certifies the factorization of each integer factor; through d=8, it independently compares the union with direct factorization of all pair sums. The receipt gaussian-cube.txt includes real, imaginary, and combined numbers of distinct actual partial-coordinate values.

| d | n | Actual distinct partial-coordinate values | Number of supporting primes |
| ---: | ---: | ---: | ---: |
| 3 | 4 | 8 | 4 |
| 4 | 8 | 34 | 13 |
| 5 | 16 | 101 | 40 |
| 6 | 32 | 335 | 120 |
| 7 | 64 | 1097 | 335 |
| 8 | 128 | 3685 | 1035 |
| 9 | 256 | 11999 | 3311 |
| 10 | 512 | 39038 | 10650 |

gaussian_codes.py tests constant-weight slices, an even-parity code, common-sign real parts and random affine binary codes, with a fixed seed in dimensions 7–10. Each candidate support is recomputed exactly from its edges. At d=10, the best observed support at sizes 4,8,16,32,64,128,256 was respectively 9,38,111,320,814,2007,4883. The script also greedily extends Gaussian generator lists from primitive pairs (a,b) with a<19 and prime norm distinct from previous choices. At d=6 it reduced the support from 120 to 112; its eight-generator result still had 1,035 supporting primes. gaussian-codes.txt records exact witness indices and generators, with no optimality claim about the sampled codes or greedy generator choices.

The common-angle or geometric-power specialization is separate: general numerical label counts and unique factorization arguments above assume pairwise distinct split rational primes. No little-o witness was obtained.

## A very large final generator

For the full independent cube, fix the first d−1 Gaussian prime factors and put H=sqrt(∏_{j<d}p_j). Let the final primitive generator be z_d=t+is with T=max(|t|,|s|). Take any signed subproduct W of the old generators omitting at least one old index. Choose a pair of sign words differing exactly on supp(W) and the final coordinate, oriented so that the first uses z_d and the prescribed signs on W. This is a pair of distinct absolute traces since the complement is nonempty. At least one of Re(z_d W) and Im(z_d W) therefore occurs as an integer factor of a pair sum. There are

    L=3^{d−1}−2^{d−1}

such old signed subproducts, including the empty product.

Writing W=A+iB, select the actual factor that occurs and associate to it one of the integer coefficient rows (A,−B) and (B,A), up to sign. Rows attached to distinct signed W are never proportional: proportionality, allowing either coordinate selection, would say W/W' is a rational number or i times a rational number. Its valuations at every π_j and conjugate(π_j) would then agree. Their difference recovers the signed exponent of old index j in W minus that in W', so this forces the same signed word. All coefficients have absolute value ≤H and every two row determinants are nonzero integers of magnitude ≤2H².

For two selected evaluations F,F' at (t,s), their gcd divides the row determinant, since it divides that determinant times both t and s and gcd(t,s)=1. Also at most one evaluation has magnitude <T/(2H), by inverting any two-row coefficient matrix and using that its determinant is a nonzero integer. If k is the number of supporting primes, there are at most k evaluations with a prime power >2H²: such a power from any given prime can appear at most once. Whenever k<L−1 there is therefore an evaluation with magnitude at least T/(2H) all of whose prime-power parts are ≤2H². This proves

    k ≥ min(L−1, log(T/(2H))/log(2H²)).

In particular a last generator with log(T/H)≥c (n/log n) log(2H²) for a fixed c>0 cannot give little-o witnesses. This excludes only a sufficiently extreme growth jump, not the balanced independent cube.

gaussian_special.py also tested six structured generator sequences, checking all pair sums against the exact identity. At d=8, n=128, z_j=2^j+i (j starting at 1) produced 2,330 primes; z_j=2j+i produced 1,327; z_j=(16+2j)+i (j starting at 0) produced 2,490; consecutive-ratio generators produced 2,414. Complex powers of the same 2+i and Gaussian factors 2^{2^j}+i were checked through d=6, giving 165 and 523 primes respectively at n=32. gaussian-special.txt records all tested inputs and counts. These are examples, not an extremal census.

gaussian_freesearch.py also optimizes the actual freely chosen supporting-prime union by swapping individual sign classes, without requiring the sign set to be an affine code. Every recorded set and its complete prime union are in gaussian-free.txt, and each final score was independently reconstructed from the edges. At ambient d=9 the best sampled counts for sizes 4,6,8,12,16,24,32 were 8,17,26,53,84,154,237. These are heuristic upper bounds, not minima.

gaussian_energy.py checks all unordered sums and products, including repetitions. In every tested full cube for 3≤d≤11 all unordered products were distinct. At d=11 there are 1,024 vertices, exactly 524,800 distinct unordered products and 521,051 distinct unordered sums. The ordered additive and multiplicative energies are 2,126,588 and 2,096,128 respectively; the second is the Sidon minimum 2n²−n. These finite checks do not prove an energy bound for the infinite family.
