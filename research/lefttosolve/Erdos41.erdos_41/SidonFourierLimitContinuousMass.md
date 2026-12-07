# Continuous mass in every unrestricted single-rank B₃ Fourier law

Let n→∞ along any triangular array of n-site integer B₃ rows, of arbitrary diameter. For uniform θ let X_n=n^(−1/2)Σ_a e(aθ), and suppose |X_n|² converges weakly to a probability law ν on [0,∞). Write N for the complement of all atoms of ν. Then

    ∫_N u² dν(u) ≥ 1/8,              ν(N) ≥ 1/18432.

Thus a positive fraction of the scalar probability law is nonatomic, even for unbounded physical span. On bounded-cubic spans the stronger absolute continuity and total-variation theorem remains in [SingleRankFourierDensityCompactness.md](SingleRankFourierDensityCompactness.md). The argument here does not choose a single physical scaling of the entire row.

For every 0<r<1 and all large n, choose the correlated shift from [SingleRankSidonShiftGap.md](SingleRankSidonShiftGap.md). Its covariance has modulus r by continuity and Parseval. Rotate the shifted copy to give real covariance r. A subsequential joint limit (X,Y_r) has |X|²,|Y_r|² distributed as ν. A different coupling is permitted at every r. Write U=|X|², V=|Y_r|² and D_r=(X−Y_r)/√(2(1−r)). Sidon pairings and the uniform sixth bound give

    E U²=2,   E UV=1+r²,   E(U−V)²/[2(1−r)]=1+r,    E|D_r|⁴≤2.

Indeed each finite normalized difference is a trigonometric sum with coefficients of squared norm exactly one, so its fourth moment is at most two. The equal-weight copies have sixth moments at most six, giving uniform integrability of the original joint fourth-degree products. Also ∫u³dν≤6 by lower semicontinuity.

Set W_r=(U−V)²/[2(1−r)]. Along r↑1 this is uniformly integrable. For any events E_r of probabilities tending to zero under their respective coupling, W_r≤(|X|+|Y_r|)²|D_r|² yields E[W_r 1_(E_r)]≤√2 (E[(|X|+|Y_r|)⁴ 1_(E_r)])^(1/2)→0. The last conclusion uses (s+t)⁴≤8(s⁴+t⁴) and the same finite fourth moment distribution for both coordinates under all couplings. Also |U−V|→0 in probability by the exact second identity.

For any atom u, the contribution E[W_r 1_(U=u)] tends to zero. On V=u it vanishes identically. On |V−u|≥ε while U=u the probability tends to zero. On 0<|V−u|<ε it is controlled by uniform integrability and the marginal probability ν((u−ε,u+ε) minus {u}), which tends to zero as ε↓0. First sum over a finite collection of atoms, then choose it to account for all but arbitrarily small mass of the countable atomic part; uniform integrability again controls the remainder.

Consequently lim_(r↑1) E[W_r 1_(U∈N)]=2. In the displayed upper bound W_r≤(|X|+|Y_r|)²|D_r|², the factor (|X|+|Y_r|)² can be replaced by 4U with o(1) error in expectation against |D_r|². Indeed ||X−Y_r||₄≤√(2(1−r)) 2^(1/4), the two marginal fourth norms are fixed, and Hölder bounds the L² norm of the difference between the quadratic factors. Cauchy–Schwarz now gives

    2 ≤ 4 sqrt(2 ∫_N u² dν).

Finally Hölder gives ∫_N u² dν≤6^(2/3)ν(N)^(1/3). These two inequalities give the stated constants. The same reasoning applies to Sidon arrays with uniformly integrable fourth moments of the original endpoint and no dominant site, with the probability bound adjusted to any available third moment of intensity.

