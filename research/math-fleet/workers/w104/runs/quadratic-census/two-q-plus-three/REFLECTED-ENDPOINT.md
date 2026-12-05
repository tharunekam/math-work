# Eight at the reflected endpoint x^(Q+5)

For odd m≥5 and Q=2^m, the monomial x^(Q+5) on GF(Q²) has differential uniformity at least eight. The argument strengthens the two-slice proof for x⁴N(x) from NORM-CUBIC-SLICES.md. In its notation the image on relative trace B=Y+1 has imaginary coordinate Y⁵+Y and real-coordinate linear variation M_Y(A)=Y(A²+A)²+(Y+1)(A²+A). The kernel has size four precisely when Y∉{0,1} and Tr(1/Y)=1. The source proves that any two distinct Y,C over a common nonzero imaginary coordinate have real-coordinate images summing to the whole base field; consequently every pair of affine translates meets.

Let v∉{0,1}, s=(v⁴+v+1)^(−1/4), Y=sv, C=s(v+1). Here the denominator has trace one. Expansion gives Y⁵+Y=C⁵+C≠0. We have

    Tr(1/Y)=1+Tr(U³+U),       U=1/v;
    Tr(1/C)=1+Tr(V³+V),       V=1/(1+v)=U/(1+U).

We need U∉{0,1} for which both rightmost traces vanish. Write f(U)=U³+U and χ(x)=(−1)^Tr(x). The involution U↦V permutes Ω=K∖{0,1}. The number N of parameters is

    4N=Q−2+2Σ_{U∈Ω} χ(f(U))+Σ_{U∈Ω} χ(f(U)+f(V)).

The curve y²+y=f(U) has genus one, with one rational point over its order-three pole at infinity. Thus the first sum is at least −2√Q−2 after omitting U=0,1. To bound the combined sum, put w=U+V=UV. Then f(U)+f(V)=w³+w²+w, so its trace is Tr(w³). The map onto its values w has exactly two preimages for w∈K* with Tr(1/w)=0, since U²+wU+w=0, and no others. Neither preimage is 0,1. Consequently the combined sum is

    Σ_{w≠0} χ(w³) + Σ_{w≠0} χ(w³+1/w).

The first term is −1 since cubing permutes K for odd m. The curve y²+y=w³+1/w has two rational poles of odd orders three at infinity and one at zero. Its smooth projective model has genus two, and each pole has exactly one rational point above it under this totally ramified cover. Hasse–Weil bounds the second term below by −4√Q, giving

    N ≥ (Q−7−8√Q)/4 > 0 whenever Q≥128.

Thus there are distinct size-four slices sharing a real output. This proves the eight-input lower bound. Direct parameter counts at odd m=5,7,9,11,13,15 were 0,28,144,484,1976,8460. At m=5 a direct certificate supplies the lower bound eight despite zero two-heavy parameters. In GF(2¹⁰) represented in the polynomial basis modulo X¹⁰+X³+1 (integer encoding 0x409), all eight inputs 40, 41, 126, 127, 894, 895, 1020 and 1021 have increment-one derivative 684 for x³⁷. The residue class of X has order 1023 by enumerating its full multiplicative period. A complete direct evaluation gives ω₀=718, ω₂=140, ω₄=136, ω₆=20, ω₈=10. Thus the eight-input conclusion holds for all odd m≥5.

For the Artin–Schreier genus and ramification formula see Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 3.7.8; a [derivation in terms of pole orders](https://math.uchicago.edu/~may/REU2025/REUPapers/Rajkumar.pdf) is also available.
