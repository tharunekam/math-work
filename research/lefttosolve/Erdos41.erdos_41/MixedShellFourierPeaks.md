# Simultaneous peaks under the spectrum of the old sites

Let A be a finite integer B₃ set. Take a nonempty O⊆A and pairwise disjoint high-site sets H_j⊆A∖O with sizes n_j≥2. No diameter, spacing, or equality of sizes is required. Put S_F(θ)=∑_{x∈F} exp(2πixθ) and give the circle the probability measure ν(dθ)=|S_O(θ)|² dθ/|O|. Define X_j=|S_{H_j}|²/n_j and v_j=1−1/n_j.

Exactly E_ν X_j=1 and Cov_ν(X_j,X_k)=1_{j=k}v_j. For any positive thresholds t_j the simultaneous-peak event satisfies

    ν{X_j≥1+t_j for every j} ≤ 1 / (1+∑_j t_j²/v_j).

The same formula holds on the uniform q-frequency grid whenever q is larger than three times the diameter of A. It also holds for nonempty arbitrary finite old-site weights f with |S_O|²/|O| replaced by |S_f|²/∑|f|². The conclusions concern the mass of a family of frequencies. A single prescribed small-modulus character can have large amplitude in every shell.

For the first moments, the frequencies of S_O(|S_{H_j}|²−n_j) are disjoint from A. For the covariance, the shell polynomials are orthogonal, and their squared norms are |O|n_j(n_j−1). Both assertions follow before integration from the finite signed uniqueness in [MixedShellCharge.md](MixedShellCharge.md); the same proof accommodates site weights. On a grid the frequencies all lie in the same integer interval of length three times the diameter, so the stated size prevents aliasing. For the probability inequality form Y=∑(t_j/v_j)(X_j−1). It has mean zero and variance b=∑t_j²/v_j. The stated event implies Y≥b. The pointwise square (Y+1)² is at least (b+1)² on that event; its expectation on the whole circle is b+1.

In particular, with arbitrary varying old sets and k disjoint high shells the average of the X_j has exact variance ∑v_j/k²≤1/k under the corresponding old spectral measure. An event of fixed positive old spectral mass cannot keep this average above 1+ε as k tends to infinity. For a fixed old set and an infinite sequence of disjoint shells, the averages converge to 1 almost everywhere: Chebyshev and Borel–Cantelli give the assertion along k=m², and nonnegativity interpolates between two consecutive squares.

The common-old limiting quadratic operator in [FiniteAngularEscapeCone.md](FiniteAngularEscapeCone.md) and asymptotic angular block analysis in [AngularFourierBlockDesign.md](AngularFourierBlockDesign.md) give complementary limit formulations. The present identities apply at each finite size and also give zero inner product if each shell carries its own possibly overlapping old-site set as in the accompanying weighted formula.

The exact finite regression `checkers/mixed-shell-fourier.js` uses Gaussian-integer site coefficients. On the stated 14-site B₃ row it checks independent unordered triple sums, disjointness of 270 signed exponents from the sites and from the other shells, and three squared norm identities by integer arithmetic.
