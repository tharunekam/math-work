# The full defect-one series with prime-power odd totient part at 3/4

Fix an odd prime ℓ. Consider all positive integers m satisfying

    4φ(m)−3m=1,       3m+1=4φ(m)=2^T ℓ^b,       b≥1.

For real J≥2 the number N_ℓ(J) of such solutions with J≤max(T,b)<2J obeys

    N_ℓ(J) ≪_ℓ J^(5/3) log(2J).                                     (1)

In particular the entire actual defect-one weight ∑1/log²(8φ(m)) over prime-power odd parts is finite, including comparable T,b with bounded gcd. The preceding w28 note b10ab9523a7d8fcb463c3e59a42357ceeef4286e proves the uniform finite-base restriction ℓ≤2^34. The exponent-radical lemma used below is from e183585c4184fba577dce0a18902d4804c7c7895. Those two inputs have paper reviews a4613cbc9b6ed7e2c098a8ee69610b2e615f8256 and 725e9a3b37b5221421a880211834374df9df082a, respectively. The counting argument uses the prime divisors of the actual integer m in addition to those inputs. All logarithms in this note are natural.

## Two congruences bound the order at nonproportional primes

Write N=3m+1. The defect-one equation forces gcd(m,φ(m))=1, hence m is squarefree. Its ratio exceeds 3/4 so 2,3 do not divide m. For every p|m we have p∤2ℓ from N≡1 modulo p, and p−1 divides φ(m). Write

    p−1=2^a ℓ^e,        a≥1, e≥0.

The identities used at p are

    2^T ℓ^b ≡ 1 (mod p),      2^a ℓ^e ≡ −1 (mod p).

If Te−ab≠0, raising the former congruence to e and dividing it by the latter raised to b gives 2^(Te−ab)≡(−1)^b modulo p. Negative powers are legitimate since p is odd. Consequently H=ord_p(2) divides the positive integer 2|Te−ab|. Also H|p−1, so H is of the form 2^iℓ^j with i,j≥0. These facts impose simultaneous size and prime-support restrictions on H. Call these p nonproportional primes for the pair (T,b).

Partition possible log p into dyadic ranges K≤log p<2K, K=1,2,4,… . We have log p≤log m≤C_ℓ J. The integer exponents a,e are O_ℓ(K) on such a range, so every nonproportional p occurring for at least one solution in the J block has

    H≤C_ℓ J K.                                                        (2)

Let P(J,K) be the set of all distinct such p in this K range. A direct count using the O_ℓ(K²) possible (a,e) gives ∑_{p∈P(J,K)}log p≪_ℓ K³. A different estimate groups the primes by H. At a fixed H they all divide 2^H−1, so the sum of their logarithms is at most H log 2. For any X≥2,

    ∑_{2^iℓ^j≤X} 2^iℓ^j ≪_ℓ X log(2X),

since each fixed j≤log X/log ℓ contributes at most 2X by summing a geometric progression. By (2) and K≤C_ℓ J, this yields

    ∑_{p∈P(J,K)} log p ≪_ℓ min(K³, JK log(2J)).                      (3)

The number of (T,b) pairs needs a separate estimate, because an individual p may occur in many m. For any p∈P(J,K), all solutions to 2^Tℓ^b≡1 modulo p are separated in the exponent plane: two distinct such pairs have sup-norm distance ≥c_ℓ K. Indeed for their difference (v,w), if |v|,|w|<K/[2 log(2ℓ)], the integers 2^(max(v,0))ℓ^(max(w,0)) and 2^(max(−v,0))ℓ^(max(−w,0)) are both at most exp(K/2)<p. They are congruent modulo p and thus equal. Unique factorization with odd ℓ forces v=w=0. Covering [0,2J]² by squares of side <c_ℓ K therefore gives O_ℓ((1+J/K)²)=O_ℓ(J²/K²) admissible pairs per p. Each pair determines at most one m. This count applies even without checking squarefreeness and the totient identity a second time.

Consequently the sum of log p over all incidences between J-block solutions and their nonproportional prime divisors is

    ≪_ℓ ∑_{dyadic K≤C_ℓ J} (J²/K²) min(K³, JK log(2J))
    ≪_ℓ J^(5/2) sqrt(log(2J)).                                        (4)

To check the last bound split at K₀=sqrt(J log(2J)). The small-K terms are O(J² K), whose dyadic sum is O(J²K₀). The large-K terms are O(J³ log(2J)/K), whose dyadic sum is O(J³ log(2J)/K₀). Incidences are counted with one factor for each distinct p|m, as required by squarefreeness.

## Proportional primes cannot supply the whole factorization

Let g=gcd(T,b), U=2^(T/g)ℓ^(b/g), so N=U^g. A proportional prime satisfies Te=ab. Since T/g and b/g are coprime and a>0, this is equivalent to (a,e)=t(T/g,b/g) for a positive integer t. In particular p=U^t+1 is prime. If t had an odd divisor greater than one, the usual sum-of-odd-powers factorization would give a proper divisor. Thus t is a power of two. The order of U modulo p divides 2t but does not divide t because U^t≡−1 modulo the odd prime p. Since 2t is a power of two this order is exactly 2t. On the other hand p|m implies U^g≡1 modulo p, so 2t|g.

For each value of t there is at most one proportional prime. All of their t therefore sum to at most 2^(v₂(g))−1≤g−1; when g is odd there are none. Squarefreeness now gives

    ∑_{p|m, nonproportional} log p
      ≥ ∑_{p|m, nonproportional} log(p−1)
      = log φ(m) − ∑_{p|m, proportional} t log U
      ≥ log U − log 4.                                                (5)

Here log φ(m)=g log U−log 4 exactly. For g≤J^(1/6), the quantity log U=(T log 2+b log ℓ)/g is ≫J/g, so (5) is ≫J^(5/6) uniformly on all sufficiently large blocks. Combining with the total incidence bound (4) gives O_ℓ(J^(5/3)sqrt(log(2J))) solutions in this range. In particular the use of the true nonproportional factors handles balanced pairs of small gcd, which cannot be disposed of by simply counting unrestricted pairs.

## Large gcd and the weighted conclusion

For g>J^(1/6) the exponent-radical theorem for defect one gives rad(g)|U, so g=2^iℓ^j. For every possible g there are at most (2J/g)² candidate exponent pairs both divisible by g. A dyadic interval [Y,2Y) contains O_ℓ(1+log Y) numbers of this smooth form: each of O_ℓ(1+log Y) available j allows at most two i. Summing the reciprocal squares over dyadic intervals above G gives O_ℓ(log(2G)/G²) for G≥2. With G=J^(1/6) the large-g range has O_ℓ(J^(5/3)log(2J)) pairs. The finitely many smaller J may be incorporated into the constant. This proves (1).

Each J-block weight is at most O(J^(−2)) per solution since log(8φ(m))=log(2N)≫J. For J=2^h the block sum is O_ℓ((h+1)2^(−h/3)), summable over h. The finite restriction ℓ≤2^34 then permits summation over all odd prime bases. The five pure cases z=1, if included separately, have finite weight as well.

The two exponent coordinates are essential to the order bound in (2). With several odd primes in 4φ(m), eliminating a single second prime using two exponent vectors no longer bounds ord_p(2) this way. This result does not count the remaining odd parts, other defects, or all real centres, and it does not prove Erdős problem 50. It is a paper proof.
