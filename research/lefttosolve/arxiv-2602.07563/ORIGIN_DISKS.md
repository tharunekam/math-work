# Proven origin disks and the remaining full-disk target

For the actual minimum size-k matching cost C on independent rate-one exponential entries, normalize u=kz/(mn) and write F(u)=E exp((mn/k)uC). The target is nonvanishing for every feasible board throughout $\lvert u\rvert$<1.

| Result | Board scope | Evidence |
|---|---|---|
| Full conjectured open unit disk | k>=2 and max(m,n)>=18000 k^(3/2) | [Complete Lean proof](THREE_HALVES_LEAN.md), [modular receipt](long-dimension-full-lean-receipt.json), [merged research PR157 receipt](pr157/MERGED_RECEIPT.json). |
| Full conjectured open unit disk | m>=n>k and m>=C beta^(-1/3) k^(4/3) log^(4/3)(2k), beta=(n-k)/n | [Four-thirds proof](FOUR_THIRDS_FULL_DISK.md), [independent review](FOUR_THIRDS_REVIEW.md), [exact identity receipt](FOUR_THIRDS_REPLAY.json). Ordinary mathematics; C is an absolute existence constant. |
| Full conjectured open unit disk | m>=n>k and m>=C k log(2k)[(k/beta)^(1/4)+log(2k)/beta^2], beta=(n-k)/n; for beta>=epsilon and n/k<=L, C(epsilon,L) k^(5/4) suffices | [Five-fourths proof](FIVE_FOURTHS_FULL_DISK.md), [independent review](FIVE_FOURTHS_REVIEW.md), [exact inequality receipt](FIVE_FOURTHS_REPLAY.json). Ordinary mathematics; constants are existence constants. |
| Closed disk $\lvert u\rvert$<=1/512 | Every board with min(m,n)=k, including every square rank | [Square proof](FIXED_SATURATED_ORIGIN_DISKS.md), [general marked seed](UNIFORM_MARKED_PREFIX_CLUSTER.md), [extension](FINITE_HORIZON_LOG_TRANSPORT.md), [independent review](ORIGIN_TRANSPORT_REVIEW.md). Ordinary mathematics. |
| Closed disk $\lvert u\rvert$<=1/512 | max(m,n)>=48k, with every feasible shorter side | Apply the [marked prefix theorem](UNIFORM_MARKED_PREFIX_CLUSTER.md) at p=k and y=0 after transposition. Ordinary mathematics. |
| Closed disk $\lvert u\rvert$<=1/(100000 H^2), H=1+log(m/(m-k)) | Both dimensions exceed k; choose m=max(m,n) | [Finite-horizon proof](FINITE_HORIZON_LOG_TRANSPORT.md) and [review receipt](ORIGIN_TRANSPORT_REVIEW.json). Ordinary mathematics. |
| Closed disk $\lvert u\rvert$<=1/(100000(1+log(k+1))^2) | Every integer board m,n>=k>=1 | The preceding finite result uses m/(m-k)<=k+1; exactly saturated boards have the stronger 1/512 result. Ordinary mathematics. |
| Explicit fixed disk with all-order factorial cumulant bounds | Comparable boards with both sides bounded away from saturation | [Interval-jump proof](INTERVAL_JUMP_CLUSTER_EXPANSION.md), [review](independent-review/INTERVAL_JUMP_CLUSTER_REVIEW.md), [replay](INTERVAL_JUMP_CLUSTER_REPLAY.json). Ordinary mathematics. |
| Closed unit disk except $\lvert1-u\rvert$<eta, with fixed 0<eta<=1/2 | n>=(1+epsilon)k and m>=C(epsilon,eta)k, with explicit C | [Complemented proof](COMPLEMENTED_CLUSTER_DISK.md), [review](COMPLEMENTED_CLUSTER_REVIEW.md), [replay](COMPLEMENTED_CLUSTER_REPLAY.json). Ordinary mathematics; boundary uses rational continuation. |

| Nonzero natural numerator on n$\lvert1-u\rvert$<=(1-n/m)^2/20 | m>n>=k>=2, and transpose; actual transform nonzero where this intersects the open unit disk | [Reverse count cap](REVERSE_COUNT_FIRST_POLE_CAP.md), [independent review](REVERSE_COUNT_CAP_REVIEW.md), [exact receipt](REVERSE_COUNT_CAP_REPLAY.json). Ordinary mathematics; at fixed asymmetric shape the radius is of order 1/k. |

The transport proofs use actual tilted survivor masses, including the zero-population flux. They evaluate the correct finite or infinite final horizon and include all terminal paths. The exact checkers validate the finite identities and numerical inequalities; the analytic arguments establish the universal claims. The new origin-disk results have no Lean verdict or official catalog acceptance.

The unrestricted radius-one theorem is still the active research obligation. A research merge, a finite grid, or a proof of one row of this table does not complete it. The full physical bridge and long-dimension Lean sources remain available for use when that missing argument is proved.
