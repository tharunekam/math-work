# Density bound in the variable k

Let S(X) count positive k≤X for which 3^(k⁴) is 1 modulo k⁴+1, including the prime values of k⁴+1. Then, as X tends to infinity,

    S(X) ≪ X/(log log X)^(1/4).

This controls the frequency among the original inputs k. General density-zero theorems for pseudoprimes among all moduli do not by themselves give an estimate on this polynomial sequence. The proof here uses a two-adic obstruction, the prime number theorem in arithmetic progressions and a second-moment bound. It leaves the existence of a composite example open.

## Four obstructing residues

Fix v=v₂(k), s=max(3,4v+1) and take primes p≡1 mod 2^s and p≡2 mod 3. These are one reduced class modulo 3·2^s. Quadratic reciprocity gives (3/p)=(p/3)=−1 since p≡1 mod 4. Hence the order of 3 modulo p contains the full two-part of p−1, which is divisible by 2^(4v+1). In the cyclic multiplicative group modulo p, exactly four residues solve z⁴=−1 since p≡1 mod 8. If k is in one of those residues, p divides k⁴+1 and ord_p(3) fails to divide k⁴. Thus a passing input in this valuation class avoids all four residues at each such p.

## Mean and variance in a fixed valuation class

Put L=log log X and V=floor(log₂(L)/4). Select k uniformly from the exact valuation-v class among 1,…,floor(X), with 0≤v<V. Its size M_v is comparable to X/2^(v+1), uniformly. Its elements form an arithmetic progression with difference 2^(v+1), invertible modulo all selected primes. Use primes p between z=exp(sqrt(log X)) and Y=X^(1/8). For H(k) equal to the number of these local obstructions define μ=∑_p 4/p. The uniform Siegel–Walfisz theorem yields μ≫L/2^s. Indeed 3·2^s≪L on all these classes, well within the theorem's range throughout [z,Y]. Partial summation gives the main reciprocal-prime mass (log log Y−log log z)/φ(3·2^s), with numerator L/2+O(1) and φ(3·2^s)=2^s. The integrated exponential error is uniformly o(1/L).

For a single prime, the residue proportion is 4/p+O(4/M_v). For distinct p,q the Chinese remainder theorem gives proportion 16/(pq)+O(16/M_v). Expanding E[(H−μ)²] therefore gives at most μ+O((Y²+μY)/M_v). The error is o(1) uniformly, since M_v≫X/L^(1/4). For μ bounded below by an absolute positive constant this proves Pr(H=0)≪1/μ. Such a constant lower bound holds for all v<V by the preceding prime sum. Thus
    
    #{passing k≤X : v₂(k)=v} ≪ X·2^(-v)·2^s/L ≪ X·2^(3v)/L.

Sum v<V. This costs O(X 2^(3V)/L)=O(X/L^(1/4)). The remaining valuations contribute at most floor(X/2^V)=O(X/L^(1/4)), completing the proof. For each fixed v the same second moment gives the stronger O_v(X/L); no compositeness test enters the upper bound.

The finite companion enumerates fourth-power roots of −1 and directly recomputes 3^(k⁴) modulo each obstructing prime. For k≤200000 and primes through 1500 it verified 50,674 distinct exclusions. That finite set tests the algebraic condition; the asymptotic estimate is proved above.

Reference for the uniform prime number theorem: ETH Zürich, Introduction to Analytic Number Theory, Theorem 11.2, https://metaphor.ethz.ch/x/2018/hs/401-3100-68L/IANTnotes2018.pdf .