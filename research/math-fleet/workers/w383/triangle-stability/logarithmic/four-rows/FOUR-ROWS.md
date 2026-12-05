# Logarithmic population excess within every four consecutive rows

For a left-blank Rule 30 evolution, let W_t and b_t be respectively the numbers of white cells and of bad seven-windows in the moving triangular row, as in the logarithmic triangle note. Put E_t=5W_t−2(2t+1). Both the full triangle and a four-row local maximum obey

    liminf_t max(E_t,E_(t+1),E_(t+2),E_(t+3))/log₂t ≥ 3/14,
    liminf_N (5M(N)−2N²)/(N log₂N) ≥ 3/14.

This strengthens the time localization to every sufficiently late four-row window and the coefficient from 1/5. The estimates hold uniformly over the nonnegative initial bits; they do not entail a frequency statement for any given single site.

## Each mature row has many bad seven-windows

For integer s≥1 take P=2^(s+8), J=3s(2P+1)+8, A=JP. Then for every t≥A the physical row satisfies b_t≥3s. The high-clock case is the same three-distinct-defects-per-white-marker argument as in LOGARITHMIC-TRIANGLE.md.

In the low-clock case all moving sites through J−2 have common dyadic period p≤P at age A. Form 3s disjoint moving bands, with left anchors R=i(2P+1), 0≤i<3s. A single clean row throughout [R,R+2p] would be a pure 11100 phase throughout [R,R+2p+6]. Consider its five positions R+2p+k, 0≤k<5. Their values at t+p are restored to their values at t by the common prefix clock. On the other hand, their backward cones at t all stay within the pure segment, so they advance phase by p. The five observed positions distinguish the phase, contradicting 5∤p. Indeed their padded indices are bounded by R+2p+6≤J. Each band therefore contains at least one true defect in this very row. The earlier row-pair result remains valid without clock information at the right end of the band.

Since A has order s4^s, choose the largest s with A≤t, yielding liminf b_t/log₂t≥3/2. The threshold and the argument are independent of the initial positive half-line.

## A row-only certificate converts defects into white populations

For one physical row and anchor z, let its bits from z−1 to z+5 be a₀,…,a₆. Its windows are encoded in order of increasing spatial index, beginning at bit zero. In the next three time rows record the bits at z+1, z+2 and z+2, respectively. Together with the initial bit at z these are the four bits A,B,C,D. Their finite backward cones are all inside the same initial seven-bit word. Write e(X)=5·1_(X=white)−2. The 64-state nonnegative integer potential in check-four-rows.js has maximum 32, and all 128 transitions satisfy

    2·bad(word)+rank(first six) ≤ 4e(A)+5e(B)+3e(C)+2e(D)+rank(last six).

Sum over z from −t through t. The chosen spatial offsets fit entirely in each respective row's physical cone. Their sums are at most the corresponding full row E_(t+d) plus 4d, since the missing 2d sites contribute at least −2 apiece. Consecutive ranks telescope to leave at most 32. Since 4(5+2·3+3·2)=68, this gives the exact finite inequality

    2b_t ≤ 4E_t+5E_(t+1)+3E_(t+2)+2E_(t+3)+100.

Thus max_{0≤d≤3} E_(t+d)≥(6s−100)/14 at all t≥A. The claimed liminf follows. Summing the four-row inequality from t=0 to N−1 yields 2B(N)≤14∑_{t<N}E_t+O(N), since the four shifts change only the first and last three terms and |E_t|≤3(2t+1). The every-row estimate implies liminf B(N)/(N log₂N)≥3/2 by summing beyond a fixed large age and using ∑_{t<N} log₂t∼N log₂N. The same coefficient follows for the full triangle.

## Optimality of the finite four-row conversion

Consider the spatially period-seven row encoded as 27, least significant bit at the left. Its first four period words are 27,105,46,99. Each has three white cells per period. All seven initial windows are bad. Thus each of the four row excesses over a spatial period is 5·3−2·7=1, and the defect census is 7. In any inequality using only a weighted sum of these same four white excesses and a telescoping spatial potential, summation around this spatial cycle forces the total coefficient per defect to be at least seven. The achieved ratio is (4+5+3+2)/2=7. This is sharpness of the four-row conversion only; the actual single-seed asymptotic coefficient might be larger.

The exact 128 transitions and seven-cycle comparison are computationally checked in the companion script. The logarithmic asymptotic deduction here is written mathematics; verification of its new four-row Lean interface is tracked separately.
