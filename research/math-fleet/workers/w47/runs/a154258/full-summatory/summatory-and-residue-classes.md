# The full mean and its variation for Sun's Fibonacci–prime triples

Let A(n) count the indexed triples in OEIS A154258. The conditions are p an odd prime, s,t≥2, at least one of F_s and F_t odd, and p+F_s+F_t²=n. All logarithms are natural. Write φ=(1+√5)/2 and λ=log φ. Then

    Σ_{n≤X} A(n) ~ [4/(9λ²)] X log X.

The constant is 1.91930900098…. A fixed progression can behave differently. Infinitely many even n have A(n)>3.57 log n, and infinitely many even n have A(n)<0.80 log n. Infinitely many odd n have A(n)>3.63 log n, and infinitely many odd n have A(n)<0.88 log n. These statements allow the possibility of exceptional inputs with no representation. The positive representation conjecture for every n≥5 stays open.

The earlier W47 local first moment used equal index cutoffs K=o(log X). Here both indices range over their full admissible sets, with different logarithmic scales because the second Fibonacci number is squared. The secondary estimate below keeps the order-X effects of the exact Fibonacci cutoffs.

## First and second terms on any fixed progression

Fix q≥1 and a modulo q. Let R be the finite rectangle of pairs with s,t≥2, F_s≤X, F_t²≤X. Keep those with at least one odd Fibonacci number and gcd(a−F_s−F_t²,q)=1. Denote the resulting subset R_a. Let N_a be its size and D_a the sum of F_s+F_t² over all pairs in R_a, even the pairs whose sum exceeds X. For L=log X,

    Σ_{n≤X, n≡a mod q} A(n)
       = (XN_a−D_a)/(φ_E(q)L) + XN_a/(φ_E(q)L²) + O_q(X/L),

where φ_E is Euler's totient. The error constant may depend on the fixed modulus. This formula applies also to q=1.

For fixed s,t put u=F_s+F_t². The number of allowed p is the count of primes at most X−u in the class a−u, excluding 2. Each omitted prime contributes at most one per pair. A nonunit class can contain only primes dividing q, so all nonunit and p=2 corrections together are O_q(L²). Pairs outside the original rectangle contribute zero.

For a unit class b, the prime number theorem in fixed arithmetic progressions and two integrations by parts give, uniformly in 0≤z≤1,

    π(Xz;q,b) = [X/φ_E(q)] [z/L + z(1−log z)/L²] + O_q(X/L³),

with z log z taken to be zero at zero. For z≥X^(−1/2), expand 1/(L+log z) using L+log z≥L/2. The remainder is controlled by the bounded functions z, z|log z|, z(log z)² and the fixed-modulus prime number theorem with its logarithmic error of order three. When z<X^(−1/2), each side preceding the error is O(√X). This also treats the endpoint where no prime is available. The analytic input is Montgomery and Vaughan, *Multiplicative Number Theory I*, Corollary 11.19. [Prime number theorem in arithmetic progressions](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf)

Write U=F_s/X, V=F_t²/X and z=max(1−U−V,0). When 0≤U,V≤1,

    0 ≤ z−(1−U−V) ≤ UV,        0 ≤ 1−z(1−log z) ≤ 1−z ≤ U+V.

The first upper bound follows from (1−U)(1−V)≥0. For the logarithmic inequality, z(1−log z) increases from 0 to 1 on [0,1] and dominates z. The Fibonacci identities Σ_{s=2}^S F_s=F_{S+2}−2 and Σ_{t=2}^T F_t²=F_T F_{T+1}−1 give ΣU≤3 and ΣV≤2 on their respective axes. Thus Σ_{R_a}UV≤6 and Σ_{R_a}(U+V)=O(L). In the first term the total replacement error costs O(X/L). In the second it costs O(X/L), and summing the uniform prime-count error over O(L²) pairs again costs O_q(X/L). This proves the displayed two-term formula.

Choose a period P for the Fibonacci pair modulo q and modulo 2 simultaneously. Let h_a count the ordered index pairs modulo P with the oddness condition and gcd(a−F_s−F_t²,q)=1. The Fibonacci recurrence is invertible modulo q, and the permitted phases repeat. Binet's formula gives L/λ+O(1) possible first indices and L/(2λ)+O(1) second indices. Counting complete periods and the two edges gives

    N_a = (h_a/P²) L²/(2λ²) + O_q(L).

Also D_a=O(XL). In particular the average of A(n) divided by log X over the inputs n≡a (mod q), n≤X tends to

    c(q,a) = q h_a / (2 φ_E(q) P² λ²).

The formula is a limit even if h_a=0. For q=1 there are eight permitted pairs among the nine parity-period pairs; this gives 4/(9λ²). For q=2 both residue classes give the same mean constant. For any a, comparing the summatory formula with Σ_{n≤X,n≡a} log n ~ (X/q)log X yields liminf A(n)/log n ≤ c(q,a) ≤ limsup A(n)/log n in that progression.

## Exact witnesses for fluctuation in each parity

Take P=5040 and the squarefree modulus

    Q = 12953596898057907025184591362078563991214393406732990.

Its prime factors are 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 61, 71, 83, 107, 167, 181, 211, 241, 281, 421, 503, 541, 631, 911, 1009, 1427. Every factor satisfies (F_P,F_{P+1})≡(0,1), verified by 5040 iterations of the recurrence. Hence P is a common period for Q. Each of the four h_a counts all 25,401,600 ordered pairs of phases.

| Input class a modulo Q | Parity | h_a | c(Q,a) |
| --- | --- | ---: | ---: |
| 3334651878030526044746162542977309204663380188595506 | even | 5753024 | 3.576836168 |
| 8518109595172171092426472958307143796185618496644371 | odd | 5845068 | 3.634062821 |
| 1174785120190417454503294152296177362912259346327740 | even | 1281590 | 0.796804857 |
| 6346191119279713914846214248325431696637121444389925 | odd | 1400300 | 0.870610602 |

The choices of residues come from finite searches. For the first eight factors, a complete residue table applies the coprimality condition one prime at a time. For each further prime, a count of the surviving pairs in each residue supplies the next CRT coordinate. The claims require only the four exhibited classes. A second method constructs the forbidden second-index bit masks separately for each prime. For each first index it intersects the permitted masks, counts the allowed second indices, and sums over all 5040 first indices. All four counts agree. The reduced rational c(Q,a)·λ² and the complete CRT construction are in `refined-classes.json`. The 42 disjoint blocks of 120 first indices are in `independent-phase-counts.json`.

The rational estimates 0.4812<λ<0.48122 suffice for all four strict thresholds. They follow from 1.61803<φ<1.61804, the exponential sum through degree eight plus twice the ninth term at 0.4812, and the lower sum through degree seven at 0.48122. The exact rational checks are in `verify-thresholds.py`.

## Exact finite counts

A segmented sieve counted odd primes at each translated endpoint and retained multiplicity of index pairs. An independent Lehmer prime count used the same Fibonacci definition and a separate prime-counting algorithm. For X=40,000,000 the cumulative total is 1,289,493,279 triples. At X=250,000,000 it is 8,955,755,389, comprising 4,488,110,755 for even inputs and 4,467,644,634 for odd inputs. The nine exact cumulative checkpoints are in `exact-counts.json`.

Run from this directory:

    node summatory.cjs > actual.json
    node verify-summatory.cjs actual.json
    node base-spectrum.cjs > base.json
    node refine-classes.cjs base.json > classes.json
    node verify-classes.cjs classes.json
    python verify-thresholds.py classes.json

The asymptotics above are written proofs using the cited prime number theorem. The integer counts have two computational replays. Neither serves as a kernel receipt for the unrestricted pointwise conjecture. [OEIS statement](https://oeis.org/A154258)
