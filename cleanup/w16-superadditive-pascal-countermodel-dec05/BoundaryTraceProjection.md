# Trace projection and off-diagonal cap transfer without full shattering

Independent W16 graph-support continuation of BoundaryTraceCollisions.md. This is an auxiliary written theorem for actual finite two-coloured graphs, not a proof of either Erdős 77 parent obligation. It uses the written all-anchor collision identity as the input (its abstract weighted histogram identity has separately passed the native Lean gate), instead of requiring all traces to be present.

## 1. A sharp projection inequality

For a k-element anchor set S and any set G of eligible exterior rows, let x_a count the vertices of G minus S with complete red/blue trace a on S. Put L=2^k, m=sum_a x_a and V=L sum_a x_a^2-m^2. Fix any t-element P subset S, 1<=t<=k, and any specified pattern b on P. Let c be the number of eligible exterior vertices realizing b. Exactly A=L/d of the L trace labels extend b, where d=2^t. The other (d-1)A labels do not. Write X,Y for the sum of the squared counts over those two groups, respectively. Cauchy-Schwarz in each group gives

    c^2 <= A X,       (m-c)^2 <= (d-1) A Y.

Multiply the first inequality by d-1, add the second and multiply by d. Subtract (d-1)m^2 and expand. This gives the sharp finite inequality

    (d*c-m)^2 <= (d-1)*V.                                      (1)

No trace positivity, random graph hypothesis, or full shattering is needed. Equality is possible if the counts are constant on each of the two groups. All restrictions P and all patterns b obey (1) simultaneously for a fixed S. Separately, if Z of the L trace labels are absent, Cauchy-Schwarz on the L-Z nonempty labels gives

    Z*(V+m^2) <= L*V.                                          (2)

When m>0 this slightly strengthens the former missing-pattern bound Z<=L V/m^2.

## 2. Off-diagonal capacity in genuine Ramsey avoiders

Suppose the actual graph avoids monochromatic r-cliques, with 2<=t<r and R(t,t)<=k<=n-2. Every S of cardinal k contains a monochromatic t-clique P. Set U=R(r-t,r)-1. In the color of P, its common neighborhood cannot contain a clique of size r-t in that color or r in the other color. Hence its eligible exterior cell count c is at most U. Since m>=g-k, where g=|G|, (1) implies for every S

    max(0,g-k-d*U)^2 <= (d-1)*V(S).

In particular, for uniform k-element S,

    max(0,g-k-2^t U)^2 <= (2^t-1) E[V(S)].                     (3)

Unlike the earlier full-shattering transfer, this uses the multiplicities themselves. It only needs one monochromatic clique in each anchor set, not all 2^k trace labels to be present. It works even when k is too large for the prior missing-label union bound.

To apply the good-row estimate in BoundaryTraceCollisions.md, let every same-color edge codegree be at most T, write s=4T+5-n, choose G={v:|q_v|<=h} as there, and B=max(0,s+2h-1). Its exact finite estimate (4) supplies

    E[V] <= (L-1)*g*(n-k)/n
       + g*(g-1)*(n-k)*(n-k-1)/(n*(n-1))*((1+B/(n-2))^k-1).   (4)

Combining (3) and (4) is an explicit new necessary inequality for the actual graph. This retains the distinction between the agreement slack B and the Ramsey cap U.

## 3. Exact conference saturation and a growing-scale consequence

At s=0 all signed degrees vanish and every distinct pair agrees on H=(n-3)/2 exterior coordinates. Set G equal to the entire vertex set, m=n-k, L=2^k. The exact collision identity, not merely its upper bound, gives

    E[V] = (L-1)*m + m*(m-1)*
                (L*choose(H,k)/choose(n-2,k)-1).               (5)

For k=1 it is zero; for k=2 it is exactly 3. Taking t=k=2 in (3) recovers the sharp conference codegree inequality n<=4U+5, with equality at the stated boundary when U=T. For t=3 and k=6, the exact finite necessary bound is

    n-6 <= 8 U + sqrt(7*E[V]),

where (5) is used at k=6. In particular E[V]=42 n+O(1) for fixed k=6 as n tends to infinity through saturated orders, since

    L*choose(H,k)/choose(n-2,k)
      = product_{i=0}^{k-1}(1-(i+1)/(n-2-i))
      = 1-k*(k+1)/(2*n)+O(1/n^2).

For sequences of saturated actual avoiders, let t,k vary subject to 2<=t<r, R(t,t)<=k and 2^(k+t)/n -> 0. Equation (4) with B=0 yields E[V]<= (2^k-1)*(n-k). Therefore (3) forces

    n <= (1+o(1))*2^t*(R(r-t,r)-1).                            (6)

Here k=o(n); the squared error divided by n^2 is bounded by 2^(k+t)/n. This reaches k close to log_2 n when t is smaller, in contrast to the previous sufficient full-shattering scale near (log_2 n)/2.

There is also a near-saturation version of (6). It suffices that 2^(k+t)/n -> 0 and 2^(2t)*k^2*s/n -> 0. On indices with s>0 put e=2^t*k*sqrt(s/n) and h=sqrt(n*s)/sqrt(e). The degree-energy estimate gives (n-g)/n <= e/3. Moreover 2^t*k*h/n=sqrt(e) and 2^t*k*s/n=e*sqrt(s/n); hence 2^t*k*B/(n-2)->0. Since (1+x)^k<=exp(k*x) for x>=0 and exp(y)-1=O(y) as y->0, (4) gives 2^t*E[V]/n^2 -> 0. Apply (3). On indices s=0 use the exact saturated argument. This proves (6) under the displayed near-saturation assumptions too.

## 4. Exact replay and scope

Run node check_trace_projection.js. The script enumerates all labeled graphs of orders 3 through 6 and Paley graphs of orders 5,13,17,29 (the order-5 Paley graph is a deliberate repeat of a labeled case). It enumerates all anchors up to size four, all nonempty pin subsets and all their patterns, using full rows plus deterministic low-degree subsets on the stated samples. It tests (1), (2), the averaged t=2 cap using actual codegree maxima, the exact saturated moment, and the k=6,t=3 bound on the three larger Paley examples using (5) and their actual same-color triangle codegrees. These are integer comparisons; the general proof is the argument above, not a numerical extrapolation. The receipt records the actual two identical JavaScript replays; its source-blob pins refer to the initial source milestone.

TraceProjection.lean formalizes the two-block scalar argument and the corresponding finite histogram partition inequality with explicit cardinality assumptions. Its native checker is pending, and it does not formalize (3)-(6), the graph collision identity, or the registered root. The near-conference hypothesis for general critical Ramsey graphs remains unproved; (6) is conditional and does not supply the separated-scale recurrence or either limit obligation. Existing W16 and W840 primary work, signed publisher packets, and earlier evidence are unchanged.
