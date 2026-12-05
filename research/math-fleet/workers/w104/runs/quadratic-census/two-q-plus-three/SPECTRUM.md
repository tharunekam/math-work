# Full differential spectrum of x ↦ x^(2Q+3)

The exact slice intersections in [the accompanying proof](TWO-Q-PLUS-THREE.md) also give the number ω_j of full-field outputs with exactly j preimages for one fixed nonzero input difference. The following integer recurrence computes the spectrum for every half-degree m≥4 in O(m) operations.

Let Q=2^m, ε=(−1)^m and let K₀=−2, K₁=1, Kᵣ=−Kᵣ₋₁−2Kᵣ₋₂. Write

    H=(Q−1−2ε+K_m)/4−1,
    S=(Q−2)/6 for odd m, (Q−4)/6 for even m.

The number S counts nonzero imaginary coordinates with three real-coordinate slices. Count ordered distinct solutions f(B)=f(C) of f(B)=B³+B by setting s=B+C and v=B/s. The equation is s²(v²+v+1)=1. Each v∈K yields one s except for the two primitive cube roots present when m is even. The zero output accounts for two ordered collisions, and each nonzero split cubic accounts for six.

The number H counts heavy roots on these split cubics. Such a root B≠0,1 is equivalent to Tr(B)=Tr(1/B)=m mod 2. The character-indicator product gives H=(Q−1−2ε+K_m)/4−1 after subtracting B=1, with K_m=Σ_{x≠0}(−1)^Tr(x+1/x). For the recurrence, the nonsingular elliptic curve y²+xy=x³+1 has exactly Q+1+K_m points over GF(Q): for x≠0 use y=xz and Tr(x+1/x²)=Tr(x+1/x), then count the point over x=0 and the point at infinity. Its four points over GF(2) give Frobenius trace −1. The [elliptic curve point-count formula](https://crypto.stanford.edu/pbc/notes/elliptic/count.html) gives K_m=−(α^m+β^m) for α,β the roots of z²+z+2, hence the recurrence.

## Pair counts

On a split cubic the three roots sum to zero. In odd degree, either two roots are heavy or none are; let Z=H/2 count the first type. In even degree, either three roots are heavy or one is; let Z=(H−S)/2 count the first type. Denote by P_ab the number of unordered pairs of nonzero-output slices having multiplicities a,b. Then

| m | P₂₂ | P₂₄ | P₄₄ |
|---|---:|---:|---:|
| odd | 3(S−Z) | 2Z | Z |
| even | S−Z | 2(S−Z) | 3Z |

A pair with multiplicities a,b meets on Q/(ab) real coordinates by transversality. The three-way intersection is empty. The two slices at imaginary coordinate zero have a separate correction. Slice B=1 has image the trace-one hyperplane by N(A+θ)²=(A²+A+η)². Slice B=0 has image 1+{A⁴+A}. For odd m this is the same trace-one hyperplane, since A⁴+A has kernel GF(2) and image of trace zero. For even m the image of this second slice consists of elements of trace zero, so the two images are disjoint.

## Spectrum

There are Q/2−1 heavy slices across all B and Q/2+1 light slices. Put

    E22=P₂₂ Q/4 + (Q/2 for odd m, 0 for even m),
    E24=P₂₄ Q/8,
    E44=P₄₄ Q/16.

Start with all slices counted separately and then merge their pairs of equal real outputs. The resulting nonzero fiber counts are

    ω₂=(Q/2+1) Q/2 − 2E22 − E24,
    ω₄=(Q/2−1) Q/4 + E22 − E24 − 2E44,
    ω₆=E24,
    ω₈=E44.

All remaining Q²−ω₂−ω₄−ω₆−ω₈ outputs have fiber size zero. The script spectrum.py checks these formulas against all five entries of the independent brute-force distributions for every m=4,…,12. For m=4 the formula itself yields (172,48,28,8,0), proving the exact boundary value six.
