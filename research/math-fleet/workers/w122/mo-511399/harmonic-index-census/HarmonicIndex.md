# A moving-parameter construction and its exact index census

In the established harmonic four-mark family, let n be any multiple of three, n≥3. For every m≥1 define Tₘ,zₘ by

    Tₘ+zₘ√(n²−3) = (n+√(n²−3))^(2m+1)/3^m.

This has norm three. The two initial solutions are (n,1) and (n(4n²/3−3),4n²/3−1). Both coordinates obey the integral recurrence with trace 4n²/3−2. Thus Tₘ/n is an integer. With N=n(n²−4), choose a in {1,2,4,8} dividing n(n−2), n²−4 and n(n+2). The coefficient b=a(Tₘ−n)/N is integral exactly when

    4(n²−4) divides a(3^m−1)(3^(m+1)−1).

Indeed Tₘ/n is a polynomial in n² over Z[1/3]. Evaluate it at n=2 using √(2²−3)=1. Its value minus one is (3^m−1)(3^(m+1)−1)/(4·3^m), whose numerator is divisible by four. Since 3 does not divide n²−4, substitution gives the displayed divisibility equivalence. In particular n−2 divides 8(3^m−1)(3^(m+1)−1), allowing a finite exact search at each index with no independent bound on n.

There is an explicit unbounded sequence of consecutive qualifying indices. For every r≥1 take n=2·3^r, a=8. Both m=2r−1 and m=2r satisfy the divisibility criterion since n²−4=4(3^(2r)−1), and the other power of three is odd and hence 3^odd−1 is even. This gives two different positive four-mark curves on the same three heights for each r, without having to search for the first Pell return. The first pair at n=6 has b=11 and b=517.

For each qualifying ordered choice a<b, take K=N/a and

    c=K²b³+3nKb²+(3n²−3)b+a.
    u=n(n−2)/a, v=(n²−4)/a, w=n(n+2)/a,
    h=(Tₘ²+nTₘ+n²−4)/a.

The four cubic values are squares by ../harmonic-three-inputs/ChebyshevGeneral.lean (the source is also available at commit 8990e1d4 on W122). All generated values and the norm equation are checked again during the arithmetic replay. Dividing the coefficients by their common gcd and multiplying the inputs by that gcd gives the primitive models.

The exact census over indices 1 through 48 considered 2,291,282 divisors in the underlying positive divisor sets and retained 506 raw models. These give 291 distinct primitive triples at 67 values of n, reaching n=564,859,072,962 and a 3,404-digit primitive c. The ledger includes a,b,c,u,v,w,h for every row. Its decompressed SHA-256 is a0346da1a84e535957c95796b539bd825f0cdfe7039ad6ff311c42bb9c341ed8.

On every primitive triple we tested the five original points at 0,u,v,w,h, their doubles, all signed pairwise sums, and all translations of their resulting abscissae by the three rational two-torsion points. There were 29 distinct pre-translation abscissae per triple. No additional positive integral input appeared. A separate exact square search tested every positive x≤262,144 and every x within 2,048 of any one of the four marked inputs. Clearing overlap gave 78,220,763 coefficient/input tests; 4,124 additional integer square roots after a modular sieve gave no extra mark.

An independent construction allows all three coefficients to vary. Let T₀=2,T₁=n,Tᵢ₊₁=nTᵢ−Tᵢ₋₁. For odd i≥3 the integer pᵢ=(Tᵢ−n)/(n(n²−4)) supplies squares 1+n(n−2)pᵢ=(Tᵢ+2)/(n+2) and 1+n(n+2)pᵢ=(Tᵢ−2)/(n−2); both follow by factoring λ^i±1 with λ+λ⁻¹=n. Thus any primitive normalization of three distinct pᵢ has two prescribed marks. For 3≤n≤80 and 3≤i<j<k≤31 odd, we checked all 35,490 triples through x=4,096, their regular inputs, and all integral rationally parameterized heights gcd(pᵢ,pⱼ,pₖ)n(n²−4)/(n+Tₜ) for 0≤t≤31. The result was 34,164 triples with two identified inputs and 1,326 with three. These are bounded search counts.

## Reproduction

    python harmonic_index.py 1 48 | gzip -c > harmonic-index-1-48.jsonl.gz
    python harmonic_index_chords.py harmonic-index-1-48.jsonl.gz
    python harmonic_index_intervals.py harmonic-index-1-48.jsonl.gz 262144 2048
    g++ -O2 -std=c++17 chebyshev_three_coefficients.cpp -lgmpxx -lgmp -o three
    ./three 3 80 31 4096

The exact index classification concerns the displayed odd-power solution branch. Other norm-three classes, other coefficient families and sporadic sixth marks remain possible.
