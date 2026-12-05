# A large gap in sequences with Poisson pair correlations

Let λ₁<λ₂<⋯ be real numbers of mean spacing one. Assume that for every bounded interval I the number of ordered distinct pairs i,j≤N with λ_j−λ_i in I, divided by N, tends to the length of I. Then

    limsup (λₙ₊₁−λₙ) > 3/2 + 1/10,000.

The same numerical excess holds for each finite cyclic Sidon set of k marks modulo M with M≤k² and M/k≥10⁷ after normalizing its spacings to mean one. The finite proof uses uniqueness of directed differences and the density inequality M/k²≤1. It applies even when some residues have no representation. [Finite ten-point proof](singer-finite-ten-lag.md)

The infinite conclusion uses the definition of Poisson pair correlations in Altman and Chase, whose Theorem 1 gives excess 10⁻⁹. The following argument transfers the finite-lag estimate at the larger stated constant. It gives a lower bound on the extremal gap; the exact optimal value is open. [Altman and Chase, Theorem 1 and definition (1)](https://arxiv.org/html/2210.17466v1)

Suppose the limsup were at most 3/2+δ, where δ=1/10,000. All gaps are bounded since only finitely many can exceed 3/2+δ+1. Choose an initial index uniformly from 1 through N−9. The nine successive gaps form a random vector in a fixed compact cube. Pass to a subsequence along which its law converges weakly. Every limit coordinate is supported on [0,3/2+δ] because the proportion above 3/2+δ+ε tends to zero for each ε>0. Each coordinate has mean one by boundedness and the mean-spacing assumption.

Let μ_j be the limit law of the first j consecutive gaps added together. Every block of j entries in the nine-vector has this same sum law: shifting the initial index by at most eight changes the empirical average of a bounded test function by O(1/N). In particular the expectations in the ten-point Gram formula depend only on the lag. Moreover, the sum of μ₁ through μ₉ is dominated by Lebesgue measure. To see this, test first against a nonnegative continuous compactly supported function. The nine empirical lag counts enumerate a subset of all ordered distinct pairs in the first N entries, with no repeated pair; the denominators N and N−9 have ratio tending to one. The hypothesis on intervals implies convergence of the full pair-count measures against such test functions, by upper and lower step functions on a bounded interval. Passing to the subsequence proves domination, including at zero.

The transport and centered Fourier calculation in the finite ten-point proof now applies directly with no smoothing. The limit laws have density at most one jointly, mean j, nonnegative support, and the first-gap upper bound. Use the same conservative H=1/20,000,000 in the estimates; the actual smoothing half-width is zero. Jensen's deficit comparison holds with equality because U=0. The distribution of nine successive entries provides the ten partial sums, and their squared phase norm is nonnegative. The numerical upper bound is strictly negative, giving the contradiction.

An independent rational calculation rounds all Fourier coefficient magnitudes up to whole integers and uses only √3>19/11 and π<22/7. Its upper bounds at both possible endpoints of the deficit budget are less than −3. [Independent calculation](verify_ten_lag_independent.py) · [Output](ten-lag-independent-numerics.json)
