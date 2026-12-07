# One prescribed vertical row together with five diagonals

For every natural number L there is an arithmetic progression of multipliers m, coprime to 6, such that all sufficiently large members have the following property. The integer 2^k 3^l m + 1 is composite for all nonnegative k,l with l=L, with k-l in {-2,-1,0,1,2}, or with k-l congruent to 3 modulo 4. The progression depends on L. This is a partial result for Erdős 203.

## Inputs and audit

The old fifth-cover seed and modulus come from `../fifth-cover/c4-verified.json` at commit 989c90c90d67fc0ce4327b921b23373c5635157a. The old modular construction and its divisibility checks establish the five stated differences and the whole class modulo 4. It uses a seed whose seventh power is the fixed old coefficient.

The finite baseline in `s-table.json` consists of triples [order, residues, published lower bound for the number of distinct primitive prime factors]. It transcribes Tables 5 and 3 respectively in Michael Filaseta, Jacob Juillerat and Thomas Luckner, “Consecutive primes which are widely digitally delicate and Brier numbers.” The baseline primitive-prime counts are cited results. The verifier rechecks complete residue coverage and computes independently every overlap and every new capacity needed by this repair. [Paper](https://people.math.sc.edu/filaseta/ConsecutiveWDDBrierNumbers.pdf)

Run `node verify.mjs` from any directory with Node 18 or later. Its output must equal `receipt.json`. The checker uses only integer congruences for the verdict. A floating-point branching heuristic affects only the search order in the finite residue-cover proof.

## Construction

First fix l=56. Write x for the seventh power of the old seed modulo the published old modulus M. We translate the baseline k-residues by h=1139. A residue a modulo e can use a prime p of exact 2-order e by prescribing m = -3^(-56) 2^(-a-h) modulo p. At shared primes 5, 673 and 1171 we use respectively a=0 of order 4, a=10 of order 48 and a=85 of order 1170. The checker confirms agreement with x separately at each prime.

For all other original orders the checker calculates gcd(Phi_e(2),M) after stripping the prime divisors of e. It finds old prime support only at 4,48,144,336,1170,1404. Discard one original row each at (a,e)=(42,144),(62,336),(419,1404). Table 3 supplies enough fresh distinct primes for every original row retained once the three shared primes are allocated. A prime dividing Phi_e(2) and coprime to e has exact order e since X^e-1 is separable modulo that prime. Therefore primes for different orders are distinct automatically.

For a discarded row write k=h+a+ej. At e=144 split j into 0 mod 2, 1 and 3 mod 4. At e=336 split j into 0 and 1 mod 3, and 2, 5 and 8 mod 9. At e=1404 split j into 0 and 1 mod 3, and 2 and 5 mod 6. Assign a fresh prime of exact order eq to the subclass j=b mod q. Its new residue is a+eb mod eq. The audit accounts for all earlier allocations at each new order. This includes the three original primes needed at e=288.

For each new order the checker strips common factors with eM and identifies small primitive primes by trial division. If the remaining part is greater than one, it contributes at least one further prime. If it fails Fermat's congruence to base 3 and fails every exact prime-power test, it has at least two distinct prime factors. The six lower bounds and the small factors are in the receipt.

The Chinese remainder theorem now gives m=x on the part of M coprime to 6, the prescribed residues on all fresh primes, and m=1 modulo 6. Every sufficiently large member exceeds every divisor used and hence gives genuine composites. The fixed vertical row also works whenever l=56 modulo P, where P is the least common multiple of the orders of 3 at the selected vertical primes.

For arbitrary prescribed L choose any nonnegative t with t=56-L modulo P. Prescribe a new multiplier to equal 6^t m modulo all the prime-to-6 moduli just used, and to equal 1 modulo 6. Its terms at (k,l) are congruent to the original terms at (k+t,l+t). This preserves differences and sends l=L into the vertical classes already proved. There are infinitely many admissible multipliers by CRT.

The new prime prescriptions and the final translation establish no seventh-power condition on m. The old seed alone has that property. The algebraic seventh-power grid is consequently excluded from this combined theorem.
