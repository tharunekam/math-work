# A shared marginal charge over several singleton squares

Let t and u be distinct generic B marks of positive weights p and q. Their A singleton owners have weights h and v and incoming marked sets {t} and {u}. Let X_t=8M_{x_t}, L_t=8M_t, and likewise at u. Vertex stationarity gives X_t≤6p r_t and X_u≤6q r_u. The incoming Gram inequality has zero common marked weight on these A endpoints, so their total selected middle weight y satisfies 8y≤6√(pq). A face through t on the A pair therefore implies 16p≤9q. A face through u instead implies 16q≤9p. This leaves only B-pair faces whenever 9q<16p and 9p<16q.

The following are the required charges in each of the four possible faces. Entries use the same factor eight as the vertex budgets.

| Selected face | X_t | X_u | L_t | L_u |
| --- | ---: | ---: | ---: | ---: |
| x_t,x_u,t | 8vp | 8hp | 8hv | 0 |
| x_t,x_u,u | 8vq | 8hq | 0 | 8hv |
| t,u,x_t | 8pq | 0 | 8hq | 8hp |
| t,u,x_u | 0 | 8pq | 8vq | 8vp |

Each B-pair face also charges eight times its middle weight to the marked distinguishing budget of t,u. Canceling p or q in the X columns gives sharper restrictions even when an interval endpoint is zero. For instance the third face requires 4q≤3r_t and the second requires 4h≤3r_u. If K_t is the known A mass on other signatures containing t, then r_t≤1−K_t−h. The analogous inequality with v holds at u.

Fix t with the largest singleton and h in a closed interval [l,d]. For each u obtain four valid nonnegative upper bounds v_f, one for each face separately; an impossible face may be assigned zero. Allowing v=0 also includes absent companion owners. The exact two-budget upper bound for arbitrary nonnegative prices α,β is

    Σ_u v_u ≤ αX_t+βL_t + Σ_u max(0,
                 (1−8αp−8βh) v_1,
                 (1−8αq) v_2,
                 v_3−8αpq−8βhq,
                 (1−8βq) v_4).

Indeed choose a covering face for each positive companion. Faces from distinct u are distinct triples. The sum of their charges to x_t is at most X_t, and the sum of their charges to t is at most L_t. Subtract those priced charges from the corresponding v_u and apply the displayed maximum separately for each u. For an interval enclosure, lower p,q,h in subtracted costs and use the upper vertex budgets. When the linear coefficient of v_f is negative, the zero term covers all possible intermediate masses. Finally add d to bound the total singleton mass in the chosen largest-owner interval.

These restrictions apply at both five and six opposite marks. The through-vertex and same-part Gram hypotheses are those of the published finite positive stationary model. The finite weight diagnostic validates the budget-pricing arithmetic. Its arbitrary face schedules do not claim to realize a stationary tournament.
