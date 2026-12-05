# Exact spectrum on the half-field for an automorphism of odd order

Let K=F_q, L=F_(q²) and σ a binary Frobenius automorphism of K. Write k=Fix(σ)=F_Q, Q=2^m, H=[K:k]. Suppose H is odd; H=1 is allowed. The normalized power d is 1 modulo q+1 and −2^j modulo q−1, where σ(z)=z^(2^j). Let N_y=#{x∈L : x^d+(x+1)^d=y}. Put

    S=(2/H)^m Q^((H+1)/2),

where (2/H) is the Jacobi symbol, taken as 1 at H=1. Among the q outputs in K, precisely

| Fibre size N_y | Number of outputs y∈K |
|---:|---:|
| 0 | (q−S)/4+1 |
| 2 | (q+S)/2−2 |
| 4 | (q−S)/4+1 |

No half-field output has more than four inputs. This complements the even-order obstruction and general radial norm bound already proved in W104 commit fa75b6a0752252550cc7405d752c34aa2f4c6eb6, runs/norm-trace-census/THEOREM.md, and its extension-mass treatment at df1a3845.

## All possible inputs over a ground target

The exponent is a unit modulo q²−1, so y=0 has no inputs. At x outside {0,1} write n=N_(L/K)(x), n'=N_(L/K)(x+1), w=(n n^σ)⁻¹ and t=(n' (n')^σ)⁻¹. As in the odd-tower bijection, the squared derivative is Y=(w+t)x²+t. For ground Y with w≠t this forces x∈K. For w=t, the map n↦n n^σ on K^× is a permutation: a kernel element is fixed by σ², hence belongs to k and has square one. Thus w=t means n=n', or x+x^q=1. These inputs are all outside K.

For nonzero y choose the unique z∈K^× with z z^σ=y^(−2). Each trace-one pair above norm z satisfies X²+X=z, contributing two x exactly when the absolute binary trace Tr(z) is one. For x∈K outside the endpoints the power is x^(−2^j); the derivative equation requires (x²+x)^σ=y⁻¹. This gives two x exactly when Tr(y⁻¹)=0, equivalently Tr(z z^σ)=0. Therefore

    N_y=2[Tr(z)=1]+2[Tr(z z^σ)=0]+2[y=1].

At y=1, z=1 and the first two tests are complementary, so N_1=4 in every case. All other y∈K^× have size zero, two or four.

## A cycle sum for the joint traces

Set A(z)=Tr(z) and B(z)=Tr(z z^σ). Choose c∈k with Tr_(k/F₂)(c)=1. Since H is odd, translating z by c toggles A(z). The cross term in B sums to zero because Tr(c(z+z^σ))=0, and Tr(c²)=1, so the same translation toggles B. Both functions are balanced, and the two unequal joint classes have the same size, as do the two equal classes. Their correlation is

    S=Σ_(z∈K) (−1)^(A(z)+B(z)).

Every odd-degree finite field extension in characteristic two has a self-dual normal basis for its trace pairing. Choose one, α_i, ordered cyclically by σ. Its generator has relative trace one. Indeed, with c₀=Tr_(K/k)(α_0), self-duality gives 1=Σ Tr_(K/k)(α_i)α_i=c₀² and hence c₀=1. Writing z=Σ a_i α_i yields Tr_(K/k)(z)=Σ a_i and Tr_(K/k)(z z^σ)=Σ a_i a_(i+1) with cyclic indices.

For χ(a)=(−1)^Tr_(k/F₂)(a) form the real Q-by-Q matrix T[a,b]=χ(ab+a). The cycle expansion of tr(T^H) is exactly S. Additive character orthogonality gives

    (T²)[a,c]=Q χ(a)[c=a+1],       T⁴=Q²χ(1)I.
    tr(T)=Q,                         tr(T³)=Q²χ(1).

The trace of T uses Tr(a²+a)=0, and the trace of T³ uses Tr(a²+a+1)=Tr(1). Evaluating the two odd residue classes modulo four gives S=(2/H)^m Q^((H+1)/2) as claimed. The number with A=1,B=0 and with A=0,B=1 is (q−S)/4 each; the two equal classes together have (q+S)/2 elements. The dummy z=0 lies in the size-two case and is replaced by the genuine empty y=0. The two endpoints move y=1 from size two to size four. This gives exactly the displayed spectrum.

For the normal-basis theorem see A. Lempel and M. J. Weinberger, *Self-Complementary Normal Bases in Finite Fields*, SIAM J. Discrete Math., doi:10.1137/0401021. The application requires only odd extension degree.

## Independent physical inputs and subfield inheritance

The accompanying direct-ground.js constructs the binary polynomial quotient used in each small original L. It validates it by exhibiting a multiplicative cycle through every nonzero word. It evaluates x^d+(x+1)^d for every original input, classifies the outputs in K, and retains all physical inputs of a global maximum. It never reconstructs a root from the trace formula or from the norm-ratio method. The 38 original-field scans include all orientations in the selected towers, with nonsurjective j handled by replacing the initial ground field with the actual fixed field of σ. Each tested half-field histogram agrees with the exact formula. Run `node direct-ground.js` to compare every row to ground-results.json.

For Q=2,H initially 9, global maxima over the whole input field F_(2^18) for orientations j=0 through 8 are 4,18,18,10,12,12,10,18,18. For Q=4 and initial degree 5, the global maxima in F_(2^20) are 4,12,10,10,12. These are full-field direct maxima. Some attaining output words lie outside E as well as outside K; the separate exhaustive E-target parametrization describes exactly its own set of targets.

More generally replace an original ground Q₀ by Q₀^s, with s odd, retaining the same odd tower parameter h and oriented Frobenius j. On the original field F_(Q₀^(2h)) the larger exponent agrees with the original orientation sj modulo h. In fact Q₀^h−1 divides Q₀^(sh)−1 and Q₀^h+1 divides Q₀^(sh)+1. The two coprime moduli therefore give the same residue modulo Q₀^(2h)−1. Every original witness transfers, including its two endpoints if present.

In particular, at h=9 every odd binary ground degree m with 9∤m inherits at least ten inputs in one fibre for every j coprime to 9. For m coprime to 9 and mj congruent to 1,2,7 or 8, eighteen inputs transfer; if mj is 4 or 5 there are twelve. When mj is 3 or 6 there are ten. At h=5 every ground degree m=2s with s odd and 5∤s inherits at least ten inputs from F_(2^20) for every j coprime to 5.
