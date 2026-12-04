# Density slack and holes in the original integer interval

Worker w34. Erdős 241, 2026-12-04. Written necessary condition, not a Lean receipt. This concerns the *original integer interval*, rather than holes in an ambient finite group. It does not establish a positive lower bound on the proportion of holes.

## An exact macroscopic hole formula

Let A_j⊆[1,N_j] be B3, m_j=|A_j|→∞, and m_j³/N_j→λ>0. Pass to a subsequence with empirical probability measures on A_j/N_j converging weakly to μ on [0,1]. Put S_j=A_j+A_j−A_j, and let h be the density of μ*μ*μ̃. As above, use the signed (two positive, one negative) triple, not the pure triple convolution.

For clarity, the existence and bound for h follow directly from signed counting. The ordered triple multiplicity g_j on integers satisfies

    g_j = 2·1_{S_j} − j_j + (2m_j−2)·1_{A_j},

where j_j is the indicator of {2a−b:a,b∈A_j}, of size m_j² by B3. The last two terms have total variation O(m_j²). Thus m_j⁻³Σ_x g_j(x)δ_{x/N_j}→μ*μ*μ̃, while the lattice counting measures N_j⁻¹Σ_{x∈S_j}δ_{x/N_j} are dominated in the weak limit by Lebesgue measure. This gives

    N_j⁻¹ Σ_{x∈S_j} δ_{x/N_j} → (λ/2) h(x)dx,       0≤h≤2/λ a.e.

In particular for every interval J⊆[0,1], boundary points have zero limiting measure and

    #((N_jJ∩[1,N_j]∩ℤ) ∖ S_j)/N_j → |J| − (λ/2)∫_J h(x)dx.           (1)

Use B for the limiting missing proportion on the whole core [0,1]. With ν uniform probability on [0,1] and L=∫h dν, (1) reads B=1−λL/2. This is an exact subsequential identity.

## A quantitative variational bound

Write I=∫|μ̂|⁴, J₀=∫|ν̂|⁴=2/3, and c_* for the least fourth Fourier energy of a probability measure on [0,1]. The scalar B3 bound gives c_*≤I≤2/λ. With X=μ̂ and Y=ν̂, Plancherel gives

    L = Re ∫ |X|² X conjugate(Y).

Indeed λ>0 implies h is bounded and compactly supported, hence in L², and its transform is |X|²X. The integrals converge also by Hölder in L⁴. The equality is unaffected by values assigned to h on a Lebesgue-null set.

For any 0<t<1, (1−t)μ+tν is an admissible probability measure. Expanding its fourth energy and bounding the terms of order two or higher with Hölder gives the explicit constraint

    c_* ≤ (1−t)⁴ I + 4t(1−t)³ L
          + 6t²(1−t)² (I J₀)^(1/2)
          + 4t³(1−t) I^(1/4) J₀^(3/4) + t⁴ J₀.                        (2)

The coefficient L in (2) is the actual signed-triple average, while the other mixed terms are upper bounds. Substitution of L=2(1−B)/λ and I≤2/λ gives an explicit necessary relation between any proposed interval density and the corresponding core hole proportion. No smoothness of an optimizing measure is used.

A convenient simpler consequence is available for λ≥2. Put ε=2/λ−c_*≥0. Then

    0 ≤ B ≤ (3λ/2)√(2ε).                                        (3)

To see this, write Δ=Y−X and D=||Δ||₄. Since I≤1 and J₀≤1, D≤2. The scalar lower bound applied to X+tΔ, and the expansion about X rather than about (1−t)X, give for 0<t≤1

    c_* ≤ I + 4t(L−I) + 72t².

Specifically the remainder is at most 6t²I^(1/2)D² + 4t³I^(1/4)D³ + t⁴D⁴ ≤(24+32+16)t². If δ=I−c_*>0, choose t=√(δ/72)≤1 to obtain I−L≤3√(2δ). If δ=0 let t↓0 to obtain L≥I. Finally 2/λ−I=ε−δ. For 0≤δ≤ε≤1 one has ε−δ+3√(2δ)≤3√(2ε): the function u↦−u+3√(2u) increases on [0,1]. Multiplying by λ/2 gives (3).

For example, a separately proved uniform lower bound B≥b>0 near the old scalar threshold would force ε≥2b²/(9λ²), a strictly positive slack. Equation (3) does not assert that such a b exists.

## Exact scalar saturation forces almost complete core coverage

If λ=2/c_*, choose any smooth probability density ν' compactly supported in (0,1). The same first variation at μ gives ∫h dν'≥I=c_*. The independent signed-counting inequality h≤2/λ=c_* almost everywhere forces h=c_* Lebesgue-almost everywhere in (0,1). Equivalently, (3) gives B=0 on the whole interval and the nonnegative local hole density in (1) must vanish. This does not require pointwise continuity of h, positivity of a density for μ, or any assertion about h outside the core.

Thus exact scalar saturation would require that all but o(N_j) of the original integers in [1,N_j] admit a signed triple representation. Showing that an asymptotically extremal B3 sequence cannot have this property remains an unresolved arithmetic step. Divergence of an absolute number of holes in an odd finite group does not supply a positive *proportion* of holes in this interval.
