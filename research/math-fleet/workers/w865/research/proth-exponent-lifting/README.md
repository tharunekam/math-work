# Consequences for the exponents of Proth primes

Suppose all the signed-base limits in A392775 are 4. For each fixed prime ℓ in {3,7,11,19,23} and each integer j≥1, every sufficiently large prime of the form p=3·2^a+1 has ℓ^j dividing a. The threshold may depend on ℓ and j. For example, infinitely many such primes with bounded 3-adic valuation of a would disprove the registered limit for some single fixed admissible base. This is a necessary condition. It leaves the existence and distribution of the primes open.

## From the limit to quadratic residues

The earlier all-signed-base limit criterion gives the following directly. If c≡±3 modulo 8 and (c/p)=−1, the multiplicative order of c contains 2^a. The first 2^a triangular exponents are distinct modulo 2^a. Thus D_c(2^a)≤p=3·2^a+1. Infinitely many such p for one fixed c yield liminf D_c(n)/n≤3. For each fixed odd prime q>3, take c=q if q≡3 or 5 modulo 8 and c=3q otherwise. For a≥3, p≡1 modulo 24, so (3/p)=1. Also p≡1 modulo 4, so quadratic reciprocity gives (c/p)=(p/q) whenever p≠q. Under the asserted limits, eventually p is a nonzero quadratic residue modulo each fixed q. The same holds at q=3 since p≡1 modulo 3. In particular the Jacobi symbol (p/T) is eventually +1 for every fixed odd positive integer T. No uniformity in T is needed.

## Finite initial divisibility

The exact certificate proves that eventually M=6436192291589181796640891787359452103318070952843466071083277647293742504000 divides a. If the previous divisor M₀ divides a, write a=M₀b. Each test prime q in a step has 2^(M₀F)=1 modulo q for the displayed period F. Enumerate all b modulo F and keep those for which 1+3(2^M₀)^b is a nonzero square at every listed q. All retained residues are divisible by the displayed gain. Induct over the 34 steps. The verifier computes the square sets from actual squares, trial-divides the test primes, and checks all 11789 exponent classes and exact residual lists. The 260 test primes give a finite set of admissible bases with maximum 1964013.

For just ℓ=3,7,11, the smaller certificate proves eventual 21621600-divisibility in four steps using 24 test primes. The respective gains are 300,273,132 and 2. For ℓ=3 alone, primes 5,7,11,61 already force 60|a by testing b=0,…,59. The exceptional primes equal to a test prime form a finite set.

## Unbounded lifting

Take a prime ℓ=3 modulo 4, H=(3^ℓ+1)/4, and a fixed positive M such that each h=1,…,ℓ−1 divides M, M/h≥3, and 2^(M/h)=1 modulo H. These conditions persist on replacing M by ℓM. Suppose eventually M|a. If b=a/M is nonzero modulo ℓ, choose h in that range with hb=−1 modulo ℓ. Put m=M/h, X=2^m, T=1+X+⋯+X^(ℓ−1). All of X,T and h are fixed for that residue class of b; T is positive and odd, and X^ℓ=1 modulo T. Thus 2^a=X^(hb)=X^(-1) modulo T, and pX=X+3 modulo T.

The Jacobi symbol (X/T) is +1 since X is a power of 2 and T=1 modulo 8. Because T=1 modulo 4, reciprocity gives (p/T)=((X+3)/T)=(T/(X+3)). Reduction of T at X=−3 gives H, so the last symbol is (H/(X+3)). Here H=3 modulo 4, X+3=3 modulo 4 and X+3=4 modulo H. Reciprocity once more gives (H/(X+3))=−(4/H)=−1. The coprimality follows as well from X+3=4 modulo the odd H. This contradicts the eventual positive Jacobi symbol for each of the finitely many T used. Hence eventually ℓM|a. Induction gives arbitrary valuation. The finite checker verifies the seed congruences directly by binary modular powers for H=7,547,44287,290565367,23535794707. The proof avoids constructing the much larger T at any later step.

Run `node verify.js` here. The finite arithmetic checks and three direct sample Jacobi calculations are in receipt.json. The proof above establishes all subsequent lifts symbolically. The unrestricted Sun conjecture remains open.
