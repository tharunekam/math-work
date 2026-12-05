# A logarithmic linear excess in the white population of the Rule 30 triangle

Let x be any Rule 30 evolution whose initial negative sites are white. The nonnegative initial sites are arbitrary. Write M(N) for the total white cells over t<N and −t≤z≤t. Use the seven-site defect census B(N) of `ConeSums.lean`, on the same rows and anchors. Uniformly over all such x,

    liminf (5M(N)−2N²)/(N log₂ N) ≥ 1/5.

The preceding band argument gave a divergent excess measured in units of N. Here both the short-period regime and the growing-period regime give explicit logarithmic gain. The result controls a two-dimensional population. The question whether the central column of the single-seed orbit is half black remains open.

## Finite form

For any integer s≥1 put P=2^(s+8), J=6s(2P+1)+8, A=JP. For all N, with (v)₊=max(v,0),

    B(N) ≥ 3s(N−A−P)₊.
    30(5M(N)−2N²) ≥ 12s(N−A−P)₊ −464N−105.

The second assertion uses the independent finite triangle charge in `ConeSums.lean`. The first follows from the following dichotomy.

## A clock doubling gives spatial defects on every subsequent row

Define u(t,j)=x(t,j−t) at integer moving sites, and pad the tracked prefix as v_j(t)=u(t,j−2) for j≥0. Its first two traces are white at every time. In this notation the update of v_(j+2) uses the triple v_j,v_(j+1),v_(j+2). The indexed `clock` starts at 1. Each new site either keeps this period or doubles it. The pinned `prefix_bound` puts every trace through j on period p_j=clock(j) by age j p_j.

Call j a jump when p_(j+1)=2p_j. By definition v_(j+1) is not eventually p_j-periodic. For j≥1, apply `extend_new` with its middle column equal to v_j and its new column equal to v_(j+1). It gives v_j(t)=false for every t≥j p_j and v_(j+2)(t)=true for all sufficiently large t. This uses the lower prefix periodicity from j p_j. The constants here never use an unknown settling time for the white marker.

Any two jumps with j≥1 differ by at least 3. A jump at j+1 would force eventual constancy of v_(j+1), contradicting that this trace broke its previous period. A jump at j+2 would force eventual whiteness of the trace v_(j+2) which is eventually black from the earlier jump.

Now if the moving bit at k≥6 is white at times t,t+1,t+2, each seven-site window starting at k−6,k−5,k−4 in row t is bad. In fact each contains the five-site backward cone [k−4,k] of that bit over two ticks. If even one window agreed with a translate of 11100, the three temporal bits would be three consecutive phase positions of that word, because it advances phase by one per tick in the moving frame. The word has no run of three zeros. For distinct jump-marker sites the resulting triples of anchors are disjoint.

If there are at least s+8 jumps before column J, stop just after the (s+8)-th. Its prefix clock is P. Among the s+8 distinct jump indices, at most eight are less than 8. Each remaining j supplies a permanently white site k=j−2≥6 from age j p_j≤JP=A. Its three bad anchors occur in the physical triangle at every t≥A. Hence each such row contributes at least 3s to B.

## A slow clock exposes many independent bands

If there are fewer than s+8 jumps before J then the whole prefix through J has a single clock p≤P, with p a power of two, after age Jp≤A. Take 6s disjoint bands, starting at R=i(2P+1) for 0≤i<6s and ending at R+2p. The seven initial sites of each band lie inside the stable prefix (padded indices at most R+8≤J). All its anchors lie in the actual triangle for t≥A.

For t≥A, rows t,t+p cannot both be defect-free throughout any of these bands. If they were, each restriction on [R,R+2p+6] would agree with one spatial phase of 11100 by the seven-word overlap lemma. The left seven positions agree by stability, so the phases coincide. The rightmost seven bits after p ticks are determined by the first row on this interval; under the moving Rule 30 update they advance by p phases. This is nonzero modulo five. This is exactly `defect_band` in `DyadicBand.lean`.

The same p works in all 6s bands. Therefore the combined rows t and t+p contain at least 6s distinct defect occurrences, counting the row coordinate. Sum over A≤t<N−p. Each physical defect is used at most twice. Thus 2B(N)≥6s(N−A−p)₊, as required.

## Uniform asymptotics and verification scope

Let N_s=(s+1)(A+P) and use the largest s with N_s≤N. Then (A+P)/N≤1/(s+1) and log₂ N=2s+O(log(s+2)), because N lies between consecutive N_s and N_(s+1), both of order s²4^s. Dividing the finite estimate gives 12·(1/2)/30=1/5. Endpoints are independent of the nonnegative initial row.

The moving-prefix clock/marker interface used here was already accepted by Lean. The 128-word seven-site rank and triangle-sum integration have a separate strict 13-module gate. The new two-tick implication is independently exhaustively replayed in `check-three-white.js`; the full logarithmic combination in this note is a mathematical deduction pending its own Lean integration.
