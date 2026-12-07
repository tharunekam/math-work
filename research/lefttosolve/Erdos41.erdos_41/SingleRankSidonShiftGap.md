# A single-rank Fourier obstruction for every Sidon row

Let A be any n distinct integers, n≥2, with unique unordered pair sums allowing repeated sites. For uniform θ on the circle put X=Σ_(a∈A)e(aθ)/√n and U=|X|². The test

    b(u)=2+u(u−1)(u−4) 1_(0≤u≤4)

is continuous and bounded for u≥0. Every such row satisfies E b(U)>1/n+1/192². The law putting equal probability on 0 and 2 instead gives expectation zero. This is a quantitative all-ranks weak-law separation with no restriction on the diameter.

More generally for every T≥2 one has

    E[U³ 1_(U≤T)] + 5 E[U² 1_(U>T)] > 4 + 1/192² − 4/n.               (1)

For an ordinary B₃ row, EU³≤6. Consequently at EVERY n≥2²⁰,

    E[|X|⁶ 1_(|X|≤2048)] > 4+2⁻¹⁶.                                 (2)

In particular the entire sixth mass beyond this fixed multiple of the central scale is below 2−2⁻¹⁶. This applies at a single rank, for arbitrary diameter and arbitrary gaps. It strengthens the either-of-two-nearby-ranks conclusion in [NeighborRankSixthBudget.md](NeighborRankSixthBudget.md).

## An angle shift with intermediate covariance

The continuous function t↦|n⁻¹Σ_a e(at)| starts at 1 and its mean square is 1/n. Since 1/n<(4/5)², for some t it equals r=4/5. Let Y be X with angle shifted by t and with a unit scalar phase chosen so that C=E[X conj(Y)]=r is real. It has the same intensity distribution as X. Write W=X conj(Y), A₀=E|W|², B₀=Re E W². The fourth-order slot pairings give

    EU²=2−1/n,     A₀=1+r²−1/n,     B₀=2r²−Re d,    |d|≤1/n.

Indeed every balanced four-frequency integral pairs the two positive slots with the two negatives, with one subtraction at the all-equal index. For A₀ the two pairings give 1 and r², and the repeated sum is 1/n. For W² the two pairings both give r², and the absolute value of the repeated sum is at most 1/n since each coordinate modulus is n^(−1/2). Thus 0≤A₀+B₀≤1+3r² and

    8C²−A₀(A₀+B₀) ≥ (1−r²)(3r²−1)=207/625.                          (3)

Here A₀+B₀=2E(Re W)².

## Radial rounding of the two copies

Round a complex number x to x'=0 when |x|²<1 and to x'=√2 x/|x| otherwise. Let X',Y' be the rounded vectors and W'=X' conj(Y'). Its modulus is either 0 or 2. On its nonzero event Cauchy–Schwarz gives

    8(Re E W')² ≤ E|W'|² ( E|W'|² + Re E W'² ).                      (4)

In detail that event has probability E|W'|²/4, and E(Re W')²=(E|W'|²+Re E W'²)/2.

Set ε²=E[U(U−2)² 1_(U≤T)]+E[U² 1_(U>T)]. Then both ||X−X'||₂ and ||X²−X'²||₂ are ≤ε. The same bounds hold for Y, and |||X|²−|X'|²||₂≤ε. For U<1 the squared errors are U or U², each ≤U(U−2)². For 1≤U≤T, the squared intensity/complex-square error equals (U−2)² and the squared linear error is (U−2)²/(√U+√2)². Both are ≤U(U−2)². Above T≥2 both squared errors are at most U².

Writing C'=Re E W', A'=E|W'|², B'=Re E W'², the product differences and Cauchy–Schwarz give |C−C'|≤(1+√2)ε≤5ε/2 and |A₀−A'|, |B₀−B'|≤(2+√2)ε≤7ε/2. The norms used are ||X||₂=1, ||X'||₂≤√2, ||X²||₂≤√2 and ||X'²||₂≤2.

If ε≤1/192 these estimates give |C'|≤0.82 and A'≤1.66. Therefore the difference between the two sides' signed gaps in (3) and (4) has absolute value at most

    [8(0.8+0.82)(5/2) + (7/2)(1+3r²) + 1.66·7] ε < 55 ε.

But 55/192<207/625, contradicting (3) and (4). Thus ε²>1/192² for every T≥2.

At T=4, ε²=EU²+E[U(U−1)(U−4)1_(U≤4)]=E b(U)−1/n. For general T, expand the squared factor and use EU=1 and EU²=2−1/n to get ε²≤E[U³ 1_(U≤T)]+5E[U² 1_(U>T)]−4+4/n, proving (1). For B₃, the six positive permutations before removing repeated-index overcounts yield EU³≤6, so the tail second moment is at most 6/T. Use T=2²² in (1). Exactly 1/192²−4/2²⁰−30/2²²>2⁻¹⁶.

## Coefficients, small values and the first absolute moment

For arbitrary complex weights c_a with Σ|c_a|²=1, put γ=Σ|c_a|⁴. If γ<16/25 the proof holds verbatim with 1/n replaced by γ. The shift covariance is Σ|c_a|²e(at), of mean square γ. In all fourth pairings the equal-slot diagonal has absolute value at most γ, and exactly γ in A₀. Unimodular coefficients on all n sites therefore require no changes to (1) or (2).

There is a uniform small-ball bound for unit equal weights. Put u=1/(8·192²) and round to zero on U≤u and to radius √2 elsewhere. If p=P(U≤u), the squared L² error in intensity, also the squared complex-square error, is

    d=E(U−2·1_(U>u))² = 2−1/n+4E[U·1_(U≤u)]−4p.

The squared linear amplitude error is at most u+d/2, since (√U−√2)²≤(U−2)²/2 on the active event. If d≤1/192², then both linear and squared errors are ≤1/192 in L², contradicting the same comparison (3)–(4). Hence p<1/2−1/(4n)−1/(8·192²).

For every complex coefficient vector on every Sidon row, including concentrated coefficients,

    E |Σ c_a e(aθ)| > (1 + γ/4 + 1/(12·192²))/√2.

To see this when γ<16/25, put q(t)=t(t−√2)²(t+2√2)=t⁴−6t²+4√2 t. For t≤1, q(t)≥t(√2−1)²·2√2≥t/3, dominating t²/3 and t⁴/3. For t≥1 the squared linear rounding error is at most q(t), and (t²−2)²/q(t)=(t+√2)²/[t(t+2√2)]≤2 away from the removable point t=√2. Thus both squared rounding errors are bounded by 3q(t). The shift test forces E q(|X|)>1/(3·192²); use E|X|⁴=2−γ to get the result. For γ≥16/25 the usual interpolation bound E|X|≥(2−γ)^(−1/2) suffices, by (1−γ/2)^(−1/2)≥1+γ/4+3γ²/32. The elementary equal-weight fourth-moment bound from which this improves is recorded in [Erdélyi, §13, equations (13.1)–(13.2)](https://people.tamu.edu/~terdelyi/papers-online/springer19.pdf#page=29). That survey distinguishes bounds valid for every Sidon polynomial from supremal constructions over all idempotents.

Single-rank angular anti-concentration of this kind constrains the sixth budget of every bounded-cubic candidate. The remaining budget is strictly positive and does not by itself exclude the candidate.

