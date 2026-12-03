# Exact algebraic reformulation of the finite-height obstruction

These identities are exact. They do not rule out the p=1 branch.

Let k be a field and filter k[t] by vector spaces F_j spanned by t^n of shortest length f(n)≤j. Then F_i F_j⊂F_{i+j}, and the quotient F_j/F_{j−1} has the distinct t^n of exact rank j as a basis. Under UniqueSSR the associated graded ring is a monomial quotient of k[x_s:s∈S]. The homomorphism sends x_s to the initial class of t^s. A generator monomial for multiset M maps to zero exactly when |M|>f(sum M). Otherwise its image is the basis vector of its sum, and distinct surviving monomials have distinct sums by uniqueness. Thus the kernel is the monomial ideal spanned by the nonoptimal multisets. This also follows directly from the fact that a nonoptimal submultiset can be shortened inside every multiple. Conversely, for this specified map, if the kernel is a monomial ideal then at most one generator monomial can survive per exponent in any fixed degree, yielding UniqueSSR. Bounding f globally by h is equivalent to this associated graded algebra's positive-degree ideal having (h+1)st power zero. The polynomial ring uses infinitely many variables. The finite-generator Apéry argument cannot be applied to this algebra.

There is also a counting-function formulation. For A=S∪{0}, define formal series

    C_j(x)=[y^j] ∏_{a∈A} 1/(1−y x^a).

The coefficient of x^n counts unordered representations by exactly j elements of A, with zeros padding shorter representations. At every n of rank exactly j it equals one. At every n of rank less than j it is positive but may be arbitrarily larger than one. If the true global bound is h, then

    C_h(x)=1/(1−x)+E_h(x),

where E_h has nonnegative integer coefficients supported on A_{h−1}={n:f(n)≤h−1}. More generally the difference between C_j and the indicator series of the layer f≤j is nonnegative and supported on A_{j−1}, for every j. With H only the asymptotic bound the same statement for j=H has finitely many missing n of rank>H. In the p=1 branch the exceptional support has upper Banach density zero, but this controls the count of *positions* and not the total mass of E_H. Even a zero-density support can carry arbitrarily large coefficients. Replacing C_H by the geometric series inside a Tauberian or Fourier argument would require a quantitative bound not supplied by uniqueness. The fixed-translate counts in RANK_LOCALIZATION.md apply to a specified doubled denomination and do not give this bound.

Considering arbitrary monomial normal forms selected by a term order is also insufficient. Equal-length competing representations can be broken lexicographically even for a non-UniqueSSR system; in that case the weight-only associated graded kernel above still contains their nonmonomial difference. The stipulated kernel having no such relations in its surviving degree, together with the positive one-variable boundary, remains the unresolved algebraic constraint.
