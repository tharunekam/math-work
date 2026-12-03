# Independent check of the A353195–A364973 identity

**Verdict.** The proof in the companion note establishes the identity in every positive degree when A353195 denotes its listed, sign-normalized coefficients. The local-tangency count is identified by a published geometric result. No machine-checked Lean result or independent historical priority finding is implied by this audit.

## Geometric input

For each fixed degree d choose an irrational ellipsoid eccentricity a sufficiently large for every degree from 1 to d, and also larger than 3d. Remark 1.2.6 of Mikhalkin and Siegel identifies the unweighted invariant T_j with the genus-zero count of degree-j curves satisfying the maximal local tangency condition at a specified point. In the plane this is contact order 3j−1, as Siegel's 2025 Example 2.13 also explicitly identifies with A364973. The Reeb orbits have actions 1,2,... through the needed 3d−1 terms, so the orbit indexed by 3j−1 has multiplicity 3j−1. The weighted T-tilde in Mikhalkin–Siegel's Theorem A is therefore b_j=(3j−1)N_j.

The defining right-first lattice path above the line y=x/a−1 first runs horizontally beyond x=3d−1. Its coordinate factorial for the outer term is (3d−1)! and for a tuple d_1+...+d_k=d it is (3d−k)!. Equation (1.3.1) sums over ordered tuples of positive degrees and explicitly divides by k!. No extra multinomial symmetry factor or unordered-partition weighting is required. Multiplying the recursion by (3d)! gives [t^d](1+Σ b_j t^j)^{3d}=(3d)!/(d!)³. The OEIS implementer's independent ordered-composition form has the same factors.

Sources: [Mikhalkin and Siegel, §1.1, Remark 1.2.6 and equation (1.3.1)](https://arxiv.org/pdf/2307.13252#page=5), [Siegel, Example 2.13](https://arxiv.org/html/2511.12925v1#S2), [A364973](https://oeis.org/A364973).

## Mirror normalization and algebra

Equation (1.1) of Graefnitz–Ruddat–Zaslow gives a unit formal series M(Q)=1−2Q+5Q²−32Q³+⋯. Their Theorem 1.1 uses Q=−t³y⁻³ and yields positive coefficients. A353195's positive entries are consequently the coefficients of M(−t). The entry's informal identification of its listed coefficients with the signed M(Q) suppresses this variable change and its unit term.

Define H(z)=Σ_{j≥1} h_j z^j/j with h_j=(3j)!/(j!)³, T=z exp H, and let B be the sign-normalized unit series. Then B(T)=exp(H/3). To check the change of variables without any Laurent-series convention, set E_s=exp(sH). For a fixed d>0 and an arbitrary F, consider the coefficient of degree d in F(T)E_{−d}(1+zH′). A term F_k contributes zero when k>d. For k≤d put m=d−k. The contribution divided by F_k is [z^m]E_{−m}(1+zH′). For m=0 it equals 1. For m>0 its two terms cancel by differentiating E_{−m}, taking coefficient m−1, and dividing by m. This proves the coefficient is F_d. Substitution of F=B^{3d} gives [z^d](1+zH′)=h_d exactly. The Laurent-monomial argument in the companion note gives the same valid identity.

On the curve side, choose the k nonconstant factors from 3d slots, and assign a positive degree to each of those slots in its existing order. This is exactly the ordered composition expansion with coefficient binom(3d,k). The coefficient with a new unknown b_d is 3d b_d; all remaining products use lower indices. Since the base field is Q and d>0, induction gives equality of the two series.

Sources: [Graefnitz, Ruddat and Zaslow, (1.1) and Theorem 1.1](https://arxiv.org/pdf/2204.12249#page=3), [A353195](https://oeis.org/A353195).

## Literature check

The two OEIS entries present the equality as a conjecture or an apparent agreement. Siegel's 2025 lecture notes mention the mirror-symmetry connection of this precise curve-count sequence, while giving no proof or explicit formula for the coefficient equality in Example 2.13. Siegel's tree-formula paper computes these counts without stating this mirror identity. The newer Gräfnitz–Ruddat–Zaslow–Zhou work identifies quantum-period coefficients with logarithmic two-point invariants, a different established geometric interpretation. The searches under the sequence identifiers, the authors' names, and the geometric terms did not locate an earlier explicit proof of the asserted identification. These results do not establish historical priority.

Sources: [Siegel's tree formula](https://arxiv.org/abs/2404.14707), [Gräfnitz et al., Enumerative geometry of quantum periods](https://doi.org/10.1016/j.aim.2026.111063).
