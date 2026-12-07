# A halfword estimate for every primitive-vector fibre through 6.81658 log n

In the original signed four-mark Cayley graph of SL₂(ℤ/n), each of the positive and negative translation circles has at most O(n^0.943) points in the ball of radius floor(6.8 log n). More generally, at every n sufficiently large the following bounds apply on *every* fibre C(u,v)={g:gv=u mod n} for fixed primitive integral vectors u,v. Each such fibre contains exactly n signed matrices.

| Radius coefficient c | Number of points of C(u,v) at distance ≤ floor(c log n) |
| --- | --- |
| 6.70 | O(n^0.194) |
| 6.72 | O(n^0.421) |
| 6.724 | O(n^0.467) |
| 6.7272 | O(n^0.5) |
| 6.75 | O(n^0.695) |
| 6.80 | O(n^0.943) |
| 6.81 | O(n^0.979) |
| 6.8165 | O(n^0.99972) |
| 6.81658 | O(n^0.99998) |

Thus liminf diam(G(n))/log n ≥ 6.81658. The two translation circles take v=e₁, u=±e₁. A fixed right/left translate of a parabolic subgroup is another example. The associated integral systole and sparse protections for almost all moduli are in midpoint-systole-density.md.

## Count completions on the shorter halves

Suppose a word of signed length ≤d reduces to a point of C(u,v). Take its signed integral product W and write W=ab⁻¹ by dividing the spelling into balanced halves; |a|,|b|≤m=ceil(d/2). Then the integral vectors x=b⁻¹v and y=a⁻¹u satisfy x≡y mod n. Let H≥1 bound both ||u||₂ and ||v||₂. Every determinant-one matrix satisfies ||a⁻¹||₂=||a||₂. If x≠y, the larger matrix norm M=max(||a||₂,||b||₂) satisfies 2HM≥n. Choose one of the halves attaining M, with two choices allowed in an upper bound.

For a fixed chosen halfword (one integral matrix, irrespective of its spellings), one vector, x or y, is fixed. The other vector belongs to a specified residue class and has both coordinates bounded by HM. At most (1+2HM/n)² choices are possible. For each fixed other vector there are at most 2m+1 choices of the other integral matrix. To see this, two matrices carrying a given primitive vector to another differ on the left by an element of the integral stabilizer of their common image. That stabilizer is an integral conjugate of {Tᵏ:k∈ℤ}. The length of any signed integral conjugate of Tᵏ is at least |k|: take large powers, apply the triangle inequality for the fixed conjugation, and use the integral formula |Tʲ|=|j|. Since the two matrices have lengths at most m, their exponent labels differ by at most 2m. The same stabilizer argument bounds the total number of exact integral solutions Wv=u, |W|≤d, by 2d+1. Finally, the count of residue completions is n by choosing determinant-one integral bases with first columns v and u.

If θ≥2 and HM/n≥1/2, the partner-vector count is Oθ((HM/n)^θ). For any certified signed integral moment Σ_W ||W||₂^θ ρ^(−|W|)<∞ it follows that, simultaneously for all primitive u,v with norms ≤H,

    |C(u,v)∩Bₙ(d)| ≪θ,ρ d+1 + (d+1)ρ^ceil(d/2)(H/n)^θ.                (1)

The argument bounds the number of reached physical matrices by the number of witness pairs and never assumes uniqueness of a shortest spelling. The implicit constant is independent of H,u,v,n. In particular, at d=floor(c log n) and H≤n^s, the power of the second term is c log(ρ)/2−θ+θs, up to a logarithm. Taking s=0 and absorbing the logarithm in the strict numerical margins proves the first table.

## A union of many moving cusp fibres

There are ≫H² primitive vectors in the first quadrant with norm between H/2 and H. Use these as possible u and v. For 0<s<1/2 and H comparable to n^s, any two determinants of such vector pairs congruent modulo n coincide as integers for large n, since 2H²<n. Consider solutions shared by two distinct fibres (u,v) and (u′,v′). If some determinant t=det(v,v′) vanishes then v=v′ by primitivity and the quadrant convention. Any common solution would give u=u′, contrary to distinctness. In every other case t=det(v,v′)=det(u,u′) is a nonzero integer of magnitude ≤H². For fixed v and t the possible v′ lie on an affine integral line of spacing ||v||≥H/2, so at most a constant number occur. The same holds for u′. Writing a completion in unimodular bases as PᵤTᵏPᵥ⁻¹ shows the second constraint allows at most gcd(|t|,n) residues k: the second coordinate of Pᵥ⁻¹v′ is t. Therefore the total pairwise intersection sum over distinct fibres is

    O(H⁴ Σ_(1≤t≤H²) gcd(t,n)) = O(H⁶ τ(n)).

Here Σ gcd(t,n)≤Σ_(q|n) q floor(H²/q)≤H²τ(n). Thus if the per-fibre exponent c log(ρ)/2−θ+θs is <1, each fibre misses n−o(n) points, uniformly. Bonferroni gives ≫nH⁴ distinct original points outside the ball; the intersection error is o(nH⁴) for s<1/2. For s=0 one fixed fibre suffices.

Uniform signed congruence expansion gives gₙ(d)≫min(|B(d−1)|,|G(n)∖B(d−1)|). The injective integral ball with radius just below log(n)/log(α) already has population n^(1.61…−o(1)), above every exponent displayed below. Thus the bounds hold for each genuine rank, as well as for its exterior. The moving-fibre bounds continue to record the location of a large part of the exterior even where earlier volume estimates already imply stronger unconditional rank bounds.

| c | s with H≈n^s | gₙ(floor(c log n)) and the exterior |
| --- | --- | --- |
| 6 | 0.126 | ≫ n^1.504 |
| 6.70 | 0.01790 | ≫ n^1.07160 |
| 6.72 | 0.01484 | ≫ n^1.05936 |
| 6.7272 | 0.01370 | ≫ n^1.05480 |
| 6.75 | 0.01020 | ≫ n^1.04080 |
| 6.78 | 0.00560 | ≫ n^1.02240 |
| 6.80 | 0.00250 | ≫ n^1.01000 |
| 6.81 | 0.00100 | ≫ n^1.00400 |
| 6.8165 | 0.00001 | ≫ n^1.00004 |
| 6.81658 | 0 | ≫ n |

## Reproduction

The exact positive polynomial moment is proved in symmetric-power-late-spheres.md (3eddb13f714af121190cca15e43989ce9bc7e2e0). The standalone Node program midpoint-cusp-pressure.mjs verifies the integer certificate borel-census/midpoint-cusp-pressure.json, with rational ρ=A/B now allowed. For degree θ a common denominator of every S_j=Σ kʲ ρ^(−k−1) is A(A−B)^(θ+1). For j=0 its numerator is B²(A−B)^θ; for j≥1 its numerator is

    B² A(A−B)^(θ−j) Σ_i Eulerian(j,i)A^(j−1−i)B^i.

The file checks every component of eight positive rational supersolutions, the Taylor upper bounds on log ρ, the ten fibre/rank margins and the nine stronger fixed-fibre exponents. This is an arithmetic certificate for the growth constants. It does not order all neighbouring original sphere sizes.
