# A second-moment dichotomy for the original signed successor weights

Suppose the ordinary totient-ratio CDF has a finite positive derivative at an interior real x. Use the root notation T_n=(φ(n)/n−x)⁻¹, e_n=n/T_n, z_n=log T_n, r_n=log n/z_n, W_n=1/(e_n z_n²), U_n=(r_n+1/4)W_n on positive squarefree labels. For T₀<T_n≤X and P⁺(n)≤T_n let S_j(X)=Σ r_n^j W_n, j integer ≥0. Thus S_U=S_1+S_0/4 and S_0∼x exp(γ)F′(x)log log X. The diagnostic quantity is M(X)=S_2(X)/S_0(X).

For 0<a<4/7, D_a is the same true ordered incoming sum as in signed-offset-exponent-frontier.md, with child offset η_A≤v=p−Q_A<T_A^a, child T≤X and all original eligible children. The positive lower cutoff is the actual one η_A=c_x/[e_A log(4AT_A)]. Write J_full for the continuous prime prediction over every enlarged parent T₀<T_A≤X, P⁺(A)≤Q_A+T_A, integrating against dp/log p without ordering and without a child horizon over the whole η_A≤p−Q_A≤T_A. The continuous child height is exactly r'(p)=log(Ap)/log[pT_A/(p−Q_A)]. For a height threshold H, use the subscript >H to test that actual or continuous terminal height. The whole-model assertion below uses J_full, not just its v<T_A^a part.

Choose any one of the pair families in two-prime-subpower-signed-removal.md. Let D_a^* omit those actual two-edge entries. It is also permissible to omit a fixed finite union of such families, and to omit all their further compact I-only descendants with M(I)<4 as in that note.

1. On any sequence with M(X) bounded by M, every signed lower row D_a−LJ_a≥(c−o(1))S_U from the preceding exponent packets still has D^*_{a,≤R}−LJ_{a,≤R}≥(c/2−o(1))S_U at one fixed R=R(M,c). Here J_a is the original v<T_A^a continuous part.
2. On any sequence with M(X)→∞, there are a_X↓0, multipliers L_X↑∞, errors ε_X→0 and terminal thresholds

       H_X ≥ sqrt(M(X))/log(2+M(X)) → ∞

   such that S_{U,>H_X}(X)>0 and

       D^*_{a_X,>H_X}(X) − L_X J_{full,>H_X}(X)
                 ≥ (1−ε_X) S_{U,>H_X}(X).                            (1)

   In particular, nearly the entire original U mass of this high terminal tail is supplied by actual surviving subpower-or-smaller offsets. The full continuous prediction of the same high terminal tail is at most ε_X/L_X times its U mass. The tail need not have a fixed positive share of the total S_U. If M oscillates, these statements apply on the indicated subsequences.

Thus boundedness of the second height moment places genuine signed excess at bounded terminal height. Escape of that moment forces, on a high terminal set chosen by a single height threshold, a complete discrepancy for the original arithmetic kernel, even after the pair exclusions. There is no arbitrary selection of individual prime origins inside the height tail.

## Boundary control for every fixed polynomial height weight

Put V_k(n)=r_n^k W_n. For each fixed C≥1 and integer k≥1,

    Σ_(T₀<T_n≤X, P⁺(n)≤CT_n) V_k(n)= S_k(X)+o(S_k(X)).             (2)

Here is a direct proof. On a starting dyad Y<T_n≤2Y, use a common ordinary prefix through 2CY, with atom V(2CY)/φ(n) as usual, where V(t)=∏_(p≤t)(1−1/p). The local hit x<R_n≤x+1/Y has prefix probability O_x,C(1/Y): conditionally suppress marks from 2CY to Y² at a cost bounded below by a positive constant, then use the independent tail of mean O(Y⁻²) and bounded upper density of the full law. The random log denominator Z=log n/log(2CY) has E exp Z=O(1) uniformly, by convexity on [0,1], independence and Σ_(p≤y)log p/p=O(log y). Splitting at Z=10 log Y and using Z^k≤C_k exp(Z/2) bounds E[Z^k 1_hit] by O_k,C((log Y)^k/Y). The atom conversion now gives dyadic V_k total O_k,x,C((log Y)^(k−1)).

For a boundary child n=Ap with T_n<p≤C T_n, the exact identity p/T_A=p/T_n+R_A places p in a fixed constant-factor interval about T_A, and T_A is comparable to T_n. More explicitly T_A/T_n=(p/T_n)/(p/T_n+R_A). Its offset v=pT_A/T_n is comparable to T_A. The finite-upper-density separation r_A≥1−o(1) and log p=log T_A+O_C(1) give V_k(n)/V_k(A)≪_k,C1/T_A. The dyadic prime bound yields total O(V_k(A)/log T_A) for all boundary children of A. Their parent obeys P⁺(A)≤(C+1)T_A, and T_A<T_n. All compact exceptions have finite total as the prime cutoffs are bounded.

Let B_C^(l) sum V_k(n)/z_n^l over the enlarged CT_n set through X. It follows that B_C^(l)≤B_1^(l)+O(B_(C+1)^(l+1))+O(1) for each fixed l, with constants depending only on fixed parameters. Starting from B_C^(0)−B_1^(0), iterate k+1 times. Each original B_1^(l) with l≥1 is o(S_k) by truncation since S_k→∞; the latter follows from S_0→∞ and r≥1−o(1). The residual enlarged sum with l=k+1 is bounded uniformly in X by the dyadic estimate and Σ_m m⁻²<∞. This proves (2). In particular it applies to the actual Q_A+T_A enlarged list.

The pair removal also holds with V_k replacing U for every fixed k. In its two-step rows, p₁≈T_B, p₂≈T_A, and log T_m≥log T_A≥log T_B. Thus r_m/r_B is bounded uniformly at all sufficiently large starts, since r_B≥1−o(1). The exact V_k quotient is bounded by O_k,x(1/(uv)) as needed in that proof. Sum the row o(V_k(B)) using (2). For fixed-offset continuations the one-edge bound is (M(I)/4+o(1))V_k at every sufficiently high node: r_child/r_parent≤1+o(1) uniformly for compact offsets and r_parent≥1−o(1). Geometric continuation therefore preserves o(S_k). The constants may depend on k; no simultaneous estimates in growing k are used.

## Upper rows for large parent height

Fix a, L≥1 and an arbitrarily small τ>0. We first let an integer k≥3 depend only on these fixed parameters. Let D_{a,k}^* and J_full,k use V_k instead of U. On a true edge the ratio of child to parent V_k is exactly

    (u^(k+2)/δ) [1+(log p)/(r_A z_A)]^k,
    δ=p−Q_A,   u=z_A/log(pT_A/δ).

For all admissible offsets log p=z_A+O_x(1). At parents with r_A≥R the square-bracket factor tends uniformly to 1 as R→∞ after taking large starting accuracy, for fixed k. For all remaining parents r_A≥1−o(1) it is bounded by a constant depending on k. The same formula defines the continuous row. Set b=4/7 and u_b=7/10.

* The continuous model over the whole positive allowed interval costs at most 1/(k+1)+o(1) per unit V_k at high height, in the iterated large-cutoff, large-R limit. Enlarge the lower limit to δ=0. On δ≤T/log T, u² dδ/(δ log p)=(1+o(1))du, where du/dlog δ=u²(1−δ/p)/z_A. The part T/log T<δ≤T costs O_k(log log T/log T). The resulting upper integral is ∫₀¹u^k du.
* The actual large offsets δ≥T^b cost at most 1/(k+1)+o(1) by precisely the fixed-ratio subdivision and uniform interval-PNT upper comparison of real-successor-prime-excess.md, then the same integral. This is valid since 4/7>17/30.
* For T^a≤δ≤T^b the Brun–Titchmarsh bound on each fixed-ratio subdivision gives multiplier at most 2/θ in θ=log δ/log T coordinates. Integrating yields a high-height bound 2u_b^(k+2)log(b/a)+o(1), since du/dθ tends uniformly to u² and u≤u_b+o(1). This step can equivalently use fixed exponent bins and upper Riemann sums before refining them, as in signed-offset-exponent-frontier.md.

All these rows are uniformly bounded at low heights once a,k,L are fixed. The derivative and interval inputs are exactly those of the original full real-centre comparison. [Guth and Maynard](https://doi.org/10.4007/annals.2026.203.2.6) [Montgomery and Vaughan](https://doi.org/10.1112/S0025579300004708)

Choose k sufficiently large that

    (1+L)/(k+1)+2(7/10)^(k+2)log(b/a)<τ/2.                            (3)

On an M→∞ sequence, S_k/S_0≥M^(k/2) by the power-mean inequality. Any fixed bounded range r_A≤R contributes o(S_k), also after enlargement by (2). The incoming identity bounds S_k by the actual D_{a,k} plus the two complementary discrete ranges and bounded starting exceptions. The omitted true pair classes cost o(S_k). Applying (3) to the complementary rows plus L times the full continuous row gives eventually

    D^*_{a,k}−L J_full,k ≥ (1−τ)S_k.                                   (4)

The full model here has no child horizon or ordering restriction. Large-offset rows used to majorize actual children may likewise drop such restrictions.

## Returning to the actual U weight

For g_k(t)=t^k/(t+1/4), one has V_k=g_k(r)U and g_k increases from zero. Applying g_k(r)=∫₀^r g_k'(h)dh to each of the two nonnegative constituent measures separately expresses the left-hand side of (4) as

    ∫₀^∞ g_k'(h)[ D^*_{a,>h}−L J_full,>h ] dh.

Likewise S_k=∫g_k'(h) S_{U,>h} dh. The actual D^*_{a,>h} is at most S_{U,>h} since its ordered children are unique, root-eligible, and horizon-clipped. With h₀=sqrt M/log(2+M), the portion below h₀ of the signed integral is at most g_k(h₀)S_U=o(S_k): one has S_U/S_0≤sqrt M+1/4, S_k/S_0≥M^(k/2), and g_k(h₀)≤h₀^(k−1).

For 0<τ<1/3, if every h≥h₀ with nonempty terminal tail had D^*_{a,>h}−LJ_full,>h<(1−2τ)S_{U,>h}, the integral would be at most (1−2τ+o(1))S_k, contradicting (4). When S_{U,>h}=0 the signed integrand is nonpositive and cannot create the gain. There is therefore a single threshold h≥h₀ attaining at least 1−2τ. This proves the fixed-parameter version of (1). Choose successively a_j↓0, L_j↑∞, τ_j↓0. Along a given M→∞ sequence each fixed set of parameters works at all sufficiently late horizons, so a diagonal choice proves (1) with no uncontrolled uniform high-order limit. Since D^*_{a_X,>H_X}≤S_{U,>H_X}, (1) also proves its full-model upper conclusion.

Finally if M(X)≤M, for R≥1 the discarded high terminal U mass is at most (1+1/4)S_2/R≤5 M S_U/R, since S_U≥S_0/4. Subtracting it and removing the matching nonnegative J portion preserve half of any original positive signed constant c on taking R>10M/c. Pair removal costs o(S_U). This proves the first assertion.

## Boundary of the dichotomy

The high-tail branch does not bound the exceptional high-tail weight from below as a share of all U. Its concentrated true mass may lie at extremely small offsets or have a preceding offset too short for the two-prime sieve. The bounded-moment branch still requires control of the genuine signed surplus within bounded terminal height. Neither branch resolves the original derivative question.
