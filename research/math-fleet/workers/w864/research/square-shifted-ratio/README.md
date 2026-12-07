# When the shifted ratios of two factors form a rational square

For 1<A<B with AB=k⁴+1, write g=gcd(A−1,B−1). If (B−1)/(A−1) is a rational square, the coprime reduced numerator and denominator are squares. Write A=1+ga² and B=1+gb² for coprime a<b. Put S=a²+b².

There is a positive integer t with h=S−2abt>0, h dividing t², and k²=gab+t, where g=t²/h. Indeed k⁴=(gab)²+gS, so t=k²−gab is positive. Squaring k²=gab+t gives gh=t². Conversely, choosing any t with 1≤t≤⌊(S−1)/(2ab)⌋, h dividing t², and gab+t a square gives the required fourth-power factorization. This finite test for fixed reduced slope enumerates every positive value of g, with no cutoff on g or k. In addition h divides S² because S≡2abt (mod h) and h|t².

Because t²≥g, the bound 4ga²b²≤(S−1)² holds. Writing R=(b/a)², it follows that 4g<R+2+1/R. There is also a local restriction. Each prime ℓ dividing h divides t, hence divides a²+b². It divides neither a nor b by coprimality, so each odd such prime is 1 modulo 4. If 4|h then 2|t and a²+b²≡0 modulo 4, impossible. From t²=gh, all valuations vℓ(g) at primes ℓ≡3 (mod 4) are even.

The general two-prime order criterion and the fixed-slope finiteness theorem occur in the earlier worker note parametric-factors.md. The square reduced slope permits an explicit integer enumeration and a uniform imbalance estimate.

If A and B are primes and their product N is a base-3 Fermat pseudoprime, ord_N(3) divides g. Indeed N is prime to 3, and at A the order divides both A−1 and N−1. The identity N−1=B(A−1)+(B−1) makes it divide B−1. The symmetric argument applies at B, and the primes are distinct. Consequently N≤3ᵍ−1 and R>4 log₃(N+1)−3. For the registered problem's prime-pair case, an even prime factor would force ord_B(3)|1 and hence B|2, impossible. Both odd prime factors of k⁴+1 are 1 modulo 8 since k has order 8 at each one. Thus 8|g. Combining with the previously certified exclusion of all orders through 700 gives g≥704 and R>2813. This last numerical threshold uses that earlier worker certificate.

The normalized enumeration for all 1≤a<b≤2000 tested 1,216,587 coprime pairs and 4,980,927 possible t. In 3,058 cases g was a positive integer, and none made gab+t a square. Even where k⁴+1 was previously tested by consecutive k enumeration, the ratio and valuation inequalities apply to unbounded sizes. The Lean source states the exact two-way integer normalization. It has a separate auxiliary checker status. The existence question for arbitrary factors remains open.
