# A phase-averaged Fourier cut in the lifted difference-count variables

This ordinary derivation clarifies which information survives the translation average in direct-missing-difference-translation-averaging.md. The averaged inequality becomes an explicit linear constraint on second moments of the difference counts. It separates the specific positive degree-four pair matrix above.

## 1. Exact occupancy formula

Let A be a k-element Sidon set in {0,...,n-1}. For positive ordinary differences let P_e count pairs (a,a+e) in A. Put

F(theta)=sum_(a in A) exp(i theta a).

For every real theta,

|F(theta)|^2=k+2sum_(e=1)^(n-1)P_e cos(e theta).             (1)

This identity uses the ordinary positive differences even when theta is a cyclic Fourier grid point. In a cyclic translation of a test profile modulo n, hold the original P_e fixed. There is no need for wrapped translates of A themselves to have the same ordinary difference counts.

Every actual set satisfies

(1-P_d)[k+2sum_e P_e cos(e theta)]>=0.                        (2)

For a moment functional write R_e=L[P_e] and Q_de=L[P_d P_e]. The corresponding lifted linear inequality is

k(1-R_d)+2sum_e cos(e theta)(R_e-Q_de)>=0.                    (3)

The polynomial identity establishing (3) from the affine-square localizer uses Boolean reduction and the degree-four cardinality multiples. Its coefficients can be real. The new variables Q_de are essential. At each fixed actual A the identity is a product of scalar nonnegative quantities. Factoring their expectations separately would lose their correlation.

Equation (3) for every real theta also handles arbitrary translation-averaged profiles: their spectral weights are nonnegative and the Parseval average is a positive sum or integral of these rows. This makes (3) a compact family for an optimization over difference-count moments.

## 2. The exact parity normalization at the violated row

Use n even and the parameters from degree-four-spatial-completion.md. Let the unnormalized site DFT use exp(-2pi i ji/n). The unit cosine at k=t on the even parity circle, extended by zero, is

c_i=n^(-1/2)[1+(-1)^i]cos(2pi t i/n).

Its transform has value sqrt(n)/2 at the four frequencies t, -t, n/2+t, n/2-t and zero elsewhere. The four frequencies are distinct at the parameters under consideration. For ell_y=sum_i X_i c_(i+y mod n), Parseval gives

(1/n)sum_y ell_y^2
 = [|F(2pi t/n)|^2+|F(2pi(t+n/2)/n)|^2]/(2n)
 = [k+2sum_(e even)P_e cos(2pi t e/n)]/n.                    (4)

The parity restriction in the last expression comes from 1+(-1)^e.

Equivalently the left side of (4) is the average of the four squared linear forms from sine and cosine at frequency t on each of the two parity circles. Indeed the n shifts sample the two color components equally, and phase averaging gives equal weights for each sine/cosine pair. All four satisfy the strict missing-lag-two estimate in missing-difference-localizer-obstruction.md. The independently checked negative-subspace argument proves the same bound for every unit vector in their span.

Consequently the specific coherent fourth moments violate the row

k(1-R_2)+2sum_(e even) cos(2pi t e/n)(R_e-Q_(2,e))
 < -n t p^2/2.                                               (5)

The row is the half-sum of the two ordinary frequency constraints (3) at t and t+n/2. At least one of those individual rows is therefore violated as well.

This is a concrete qualification to any broad claim that translation averaging collapses to linear first-moment capacity counting. It removes relative Fourier phases, while the available inequalities still involve correlations between occupied differences and Fourier intensities. The separate occupancy-fourier-rounding-feasibility.md examines whether these cuts alone can bound k.

## 3. Degree-six qualification

In the equality encoding, the degree-six extension is required to annihilate all Boolean and forbidden-collision generator multiples through total degree six. These multiples identify (1-P_d)ell^2 with the degree-six square [(1-P_d)ell]^2. Positivity without those higher-degree equality multiples would define a different extension problem.

verify_occupancy_fourier_cuts.py checks the normalization in (4) at an exact integer-valued scaled wave, including non-Sidon inputs to test the identity with repeated differences. It also checks the finite rounding ingredients of the companion result.
