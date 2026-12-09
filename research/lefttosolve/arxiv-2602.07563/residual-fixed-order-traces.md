# Uniform linear growth of every fixed saturated residual cumulant

For a full matching of k columns into m≥k rows, use the owner's independent-Gamma deconvolution mC=G+D in distribution and the parent-thinning construction of D in saturated-residual-chain.md. For each positive integer r there is a finite constant M_r, depending only on r, such that
$$
                 |\kappa_r(D)|\le M_r k\qquad(1\le k\le m).
$$
In particular the saturated spectral quotient satisfies
$$
 \operatorname{Tr}C_{\rm num}^r
 =\sum_{1\le s<k,\;1\le h\le k-s}
       \left(\frac{mh}{(m-s)(s+h)}\right)^r
   -\frac{\kappa_r(D)}{(r-1)!}>0
$$
whenever k exceeds an r-dependent threshold. Here C_num denotes the numerator matrix, distinct from the random matching cost C. The threshold is not uniform in r. This result gives no simultaneous positivity assertion at a prescribed k.

## Generator and polynomial dependence

The chain at (s,q) has s original and q pending particles. Each pending particle dies at rate one. An original departure occurs at rate s, and then the next pending count is q−X+J, with X binomial(q,1/s) and J an independent Bernoulli((s−1)/m). Future reward accrues at rate v_s q, with v_s=m/(m−s). At (k,0) the reward is zero even if k=m. After the final original departure the chain and reward stop.

Extend the chain at each 1≤s<k to every integer q≥0, with independent uniform targets for its initial pending particles among the s originals. Their clocks and all targets are independent conditional on the original identities and departure times. In this extension the transform exists near zero: there are at most q+2s events, and their conditional exponential reward scales are bounded by the finite maximum of v_j for j≤s. Put c_r(s,q)=κ_r(future reward from (s,q)). It is a polynomial in q of degree at most r. Indeed, conditional on all future original paths, the initial q particles give independent identically distributed contributions, independent also of the future births' contributions. The raw moment of order j is therefore polynomial in q of degree at most j by grouping equal particle indices. Averaging preserves the degree, and the moment-cumulant formula gives the assertion. At the absorbing state take all c_r=0.

Write L for the jump generator, and Δc for a change at a jump. The first-event equation for the transform divided by the current transform is
$$
 0=u v_s q+\sum_{x'}\operatorname{rate}(x,x')
              [\exp(K(x';u)-K(x;u))-1],\qquad K=\log E e^{uD_x}.
$$
Consequently −L c_r=T_r, where T_1=v_s q and for r≥2
$$
 T_r=\sum_{x'}\operatorname{rate}(x,x')
       \sum_{\substack{\pi\in\mathcal P([r])\\|\pi|\ge2}}
       \prod_{B\in\pi}\Delta c_{|B|}.
 \tag{1}
$$
Every product on the right uses only lower-order cumulants. At the top (k,0) use the same formula and T_1=0. At every s<k the normalized source P_r(s,q)=T_r(s,q)/s is polynomial of degree at most r. This follows directly from −L c_r, since q times a first backward difference preserves the degree, as does averaging a degree-r polynomial after binomial thinning and a Bernoulli shift. The absorbing condition and the finite number of jumps give the occupation identity c_r(x)=E_x∫T_r(S,Q)dt, including signed sources. All polynomial terms are integrable for each fixed initial q.

Set
$$
 \theta_s=v_s/s,\quad y_s(q)=\theta_s q,\quad
 H_s=1+\sum_{j=1}^s(k-j)^{-1}\quad (1\le s<k).
$$
This H_s is a partial harmonic tail. Uniformly 0<θ_s≤k/[s(k−s)]≤2. Both v_s and H_s increase with s. We will prove bounds with constants and exponents depending only on r:
$$
 |P_r(s,q)|\le A_r H_s^{a_r}(1+y_s(q))^{b_r},\qquad
 |c_r(s,q+1)-c_r(s,q)|\le G_r H_s^{a_r+1}(1+y_s(q))^{r-1}.
 \tag{2}
$$
The top bound is |T_r(k,0)|/k≤A_r H_(k−1)^{a_r}. We can suppose k≥2; for k=1 the residual is zero.

## From a source bound to a one-particle difference

Two elementary constants make this step uniform. For an independent sum of Bernoulli variables Z of mean λ and 0<θ≤2, let
$$
 D_p=\sum_{i=0}^p\binom pi\sum_{a=0}^i
             \left\{\begin{matrix}i\\a\end{matrix}\right\}2^{i-a}.
$$
Then E(1+θZ)^p≤D_p(1+θλ)^p. Expand in falling factorials and use E(Z)_a≤λ^a. The braces denote Stirling numbers of the second kind, including the order-zero convention.

For a polynomial P of degree ≤r satisfying |P(q)|≤A(1+θq)^b on all nonnegative integers, use interpolation at q=0,L,2L,…,rL, where L=ceil(1/θ). The nodes obey θL≤3 and 1/L≤θ. Differentiating their Lagrange basis in the coordinate x=q/L and integrating from q/L to (q+1)/L gives
$$
 |P(q+1)-P(q)|\le A\,E_{r,b}\,\theta(1+\theta q)^{r-1},\qquad
 E_{r,b}=(1+3r)^b r(r+2)^{r-1}2^r/r!.
 \tag{3}
$$
Indeed each differentiated nodal numerator has r products with r−1 factors of absolute value at most (r+2)(1+θq), and the inverse nodal denominators sum to 2^r/r!. No parameter-dependent count of interpolation points occurs.

Couple the chains started with q and q+1 particles by adding a single tagged particle, keeping all original paths, births, and preexisting particles fixed. The timing of an original departure and the associated birth are unaffected by the tag. The tag's probability of surviving to entry into row j≤s is
$$
 p_{s,j}=\prod_{t=j+1}^s\frac{t-1}{t+1}=\frac{j(j+1)}{s(s+1)}.
$$
At row t it survives its personal clock to the next original departure with probability t/(t+1) and its uniform target survives with probability (t−1)/t.

Condition on the *order* of future original deaths. Original interarrival times remain independent exponentials of rates s,…,1. Each initial particle has an independent uniform target among the s initial originals. Preassign to every future departing original an independent uniform target among m labels, of which the s initial originals are a subset; the birth is active precisely if its chosen label is a surviving original. This implements the required probabilities and conditional uniform parents. Throughout row j the count from the chain with q particles is bounded by Z_j, the number of preexisting or newly departed sources whose target lies among the j survivors. Conditional on the order,
$$
 Z_j\ \sim\ \mathrm{Bin}(q,j/s)+\mathrm{Bin}(s-j,j/m)
$$
with independent summands. Z_j ignores every personal clock. It uses only the *other* particles' labels, so it is independent of every spacing, the tag's own label, and the tag's own clock. In particular it is independent of the tag's event of surviving to row j. The row-j duration itself is independent of this event because that event uses only preceding durations and the tag's randomness. These independence statements hold conditionally on the order, and the ensuing probabilities and estimates are uniform in that order. They do not require the true other pending population to be independent of tag survival. Also
$$
 \theta_j E Z_j = v_j q/s+(s-j)/(m-j)\le y_s(q)+1.
$$

Using the occupation identity, while the tag lives the difference of the two sources is the forward q-difference of T_r(j,·); otherwise the sources agree. Bound the tag's presence by survival to row entry and integrate over the entire row of mean duration 1/j. Apply (3) to P_r, the binomial moment bound, and H_j≤H_s. The difference of c_r is bounded by
$$
 A_r E_{r,b_r}D_{r-1}2^{r-1}
       H_s^{a_r}(1+y_s(q))^{r-1}\sum_{j=1}^s p_{s,j}\theta_j .
$$
Finally the sum is Σ_(j≤s)(j+1)v_j/[s(s+1)], at most twice Σ_(j≤s)jv_j/[s(s+1)]. Write v_j=1+j/(m−j) and use j²≤s(s+1). The sum is at most 2H_s. This proves the second bound in (2) from the first, with G_r=2^r A_r E_{r,b_r} D_(r−1).

## From lower-order differences to the next source

The base case is P_1=y, so we may take A_1=1, a_1=0, b_1=1, with the tag step supplying G_1. Suppose (2) is known below r. For a definite construction take
$$
 A=\max_{j<r}(1,A_j,G_j),\quad a=\max_{j<r}(a_j+1),\quad
 b=\max_{j<r}(1,b_j,j).
$$
At a pending death, for each j<r the absolute difference is at most A H_s^a(1+y)^b. For an original death, write Δ_j for the random change in c_j. The drift identity gives
$$
 E[\Delta_j]=-P_j(s,q)+(q/s)[c_j(s,q)-c_j(s,q-1)].
$$
At q=0 the second term is zero. Hence its absolute value is at most 2A H_s^a(1+y)^(b+1). For s≥2 the random part is the centered value of c_j(s−1,q−X+J). Compare it to the constant c_j(s−1,q). Telescoping uses at most X+1 differences at arguments between 0 and q+1. Because θ_(s−1)≤2θ_s and θ_(s−1)≤2, the factor 1+θ_(s−1)(q+1) is at most 3(1+y). The binomial bound gives ||1+X||_r≤D_r^(1/r)(1+q/s). Subtraction of the mean increases the L^r bound by at most a factor two. For s=1 the next state is deterministic, so its centered contribution is zero. Consequently, in all rows,
$$
 \|\Delta_j\|_r\le K H_s^a(1+y)^{b+1},\qquad
 K=2A[1+3^b D_r^{1/r}].
$$
Hölder's inequality bounds every product in (1), which has at most r factors. The normalized original intensity is one and the normalized pending intensity q/s is at most y. It follows that the first bound in (2) holds with
$$
 a_r=ra,\quad b_r=r(b+1)+1,\quad A_r=2\,\operatorname{Bell}(r)\max(1,K)^r .
$$
At (k,0), only the original departure occurs and the next count is J∈{0,1}. The conditional mean change of c_j equals −T_j(k,0)/k. Its centered contribution is bounded by twice the difference between c_j(k−1,0) and c_j(k−1,1). Thus the same K and A_r bound the normalized top source using H_(k−1), with no use of v_k. Applying the one-particle argument at order r closes the induction.

## Initial residual and trace

From (k,0) the true population in row s<k is bounded, throughout that row, by the number Z of the k−s departed sources whose preassigned target lies among the s remaining originals. Conditional on death order it has the binomial law with mean (k−s)s/m, independent of that row's duration, and θ_s E Z=(k−s)/(m−s)≤1. Integrating |T_r| along this chain therefore gives
$$
 |\kappa_r(D)|\le A_r\left[H_{k-1}^{a_r}
       +D_{b_r}2^{b_r}\sum_{s<k} H_s^{a_r}\right].
$$
For every nonnegative integer a,
$$
 \sum_{s<k}H_s^a\le k\int_0^1(2+\log(1/x))^a\,dx
 =k\sum_{i=0}^a\binom ai 2^{a-i}i!.
$$
Indeed H_s≤2+log(k/(k−s)) by the harmonic integral bound, and the decreasing integrand dominates the right-endpoint Riemann sum. This supplies an explicit recursive M_r independent of both dimensions.

Lastly v_s≥1. Group the pole sum by t=s+h, and retain h from ceil(t/2) to t−1. There are floor(t/2) terms each at least 2^(−r). Hence the pole sum is at least 2^(−r−2) k(k−1). In particular k>1+2^(r+2)M_r/(r−1)! suffices for the strict trace statement. This is fixed-order asymptotic information; the constants grow rapidly and do not settle the all-power criterion.
