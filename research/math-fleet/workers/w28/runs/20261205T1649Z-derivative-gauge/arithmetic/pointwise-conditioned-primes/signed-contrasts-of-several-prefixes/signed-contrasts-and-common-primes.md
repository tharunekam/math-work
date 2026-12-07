# Information in the contrasts of several independent conditional Euler masks

Suppose the ordinary distribution F of R=∏(1-1/p)^(B_p) has a finite strictly positive derivative at x∈(0,1). The prime bits are independent with P(B_p=1)=1/p. Fix a bounded interval I of positive length, Y=1/h and H=log Y. Take k≥2 independent samples from the conditional law given R∈x+hI, and let M_i be their squarefree prefixes through Y. Denote their joint law by Q and the unconditional product law by P. All constants may depend on fixed k,x,I.

Write G=gcd(M_1,…,M_k) and S=(R_(M_i)/R_(M_k))_(i<k), with R_n=φ(n)/n. For a statistic Z, D(Z) is relative entropy of its Q law with respect to its P law. At a prime p write v_p∈{0,1}^k for the vector of its bits, w(v) for the number of ones, and ξ(v)=(v_i−v_k)_(i<k). Set t_p=log(p)/H. Define Λ as the maximum over collections of primes with linearly independent, nonzero contrast vectors ξ(v_p) of

    ∑_p [(w(v_p)−1)t_p + min(t_p,1−t_p)].

The empty collection has weight zero. Independence is real linear independence in dimension k−1. A given rational contrast is allowed to retain a prime shared by several, but fewer than k, of the samples. Then

    D(S) + k E_Q log G = kH + O_k(H/log H),
    D(S) + D(G) + I_Q(S;G) = kH + O_k(1),
    E_Q[(k log G/H + Λ − k)_+] = O_k(1/log H).                          (1)

For c=30/43 put p_c(t)=1−c/t for c≤t≤1 and

    A_k(c)=∫_c^1 [k p_c(t) − p_c(t)^k] dt.

It follows that liminf D(S)/H≥A_k(c), and limsup E_Q log G/H≤1−A_k(c)/k. Here A_2(c)=(1−c)^2 and A_3(c)=(1−c)^2(4−c)/2. If q_p is the one-sample conditional inclusion probability, the common-height bound identifies a consequence for almost certain primes:

    lim_(ε↓0) limsup_(h↓0) H^(-1) ∑_{q_p≥1−ε} log p ≤ c(1−log c).      (2)

All these are necessary conditions under the specified pointwise derivative hypothesis.

## Recovering the mixed coordinates

The Euler factors 1−1/p are multiplicatively independent on a finite set of primes. Cancel zero exponents and take the valuation at the largest remaining prime. Thus each rational component of S determines all its exponent differences. The vector of differences determines v_p uniquely except at constant v_p where it cannot distinguish all zeros from all ones. G identifies exactly the all-ones case, so S together with G recovers every prefix.

Under P, conditionally on S, the unresolved coordinates are independent with all-ones odds (p−1)^(-k). Thus P(G=g|S)=C_S/φ(g)^k on its support, where the product C_S of normalizing factors lies between a positive k-dependent constant and 1. Unconditionally the G indicators are independent with probabilities p^(-k). The log ratio between its conditional and marginal prior laws on an actual realization is bounded: the nonconstant normalizing factors have bounded log product, and the remaining sum is

    ∑_(p|G) log[(p^k−1)/(p−1)^k] ≤ k log(G/φ(G)) = O_(x,k)(1).

Indeed R_G≥R_(M_i)≥R_i≥x/2 for small h. The sum is nonnegative. The single-sample prefix divergence is H+O(1). The true hit costs H+O(1) in the full law, and the posterior prefix lies within a fixed enlarged O(h) window with probability 1−O(1/H), whose prior probability is O(h). Consequently D(Q||P)=kH+O_k(1), by independence. Also E_Q ω(M_i)=O(H/log H) by the unconditional prime-count tail divided by the hit probability. The two-copy argument in [the signed-quotient paper](https://api.github.com/repos/tharunekam/math-work/git/blobs/d43f20ed96b68bbd67861cc5d9d79944b8b10efb) proves these single-sample bounds with details.

The Shannon entropy H_Q(G)≤∑ h_bin(q_p^k)≤C_k∑ q_p=O_k(H/log H), by h_bin(u^k)≤C_k u for k≥2. For any restricted law Q' on actual configurations the conditional prior formula gives

    D(Q'||P) = D(Q'_S||P_S) + k E_(Q') log φ(G) − E_(Q')log C_S − H_(Q')(G|S).

At Q'=Q this proves the first identity. The bounded log comparison with P_G, followed by the entropy chain rule for the reference P_S×P_G, gives the second.

## Several independent arithmetic restrictions on the same ratios

Fix distinct selected primes in prescribed dyads [U_i,2U_i] with prescribed nonconstant bit patterns v_i and independent columns ξ(v_i). Consider under P the event that such a selection exists and every component of log S lies in [-C h,C h]. Use a union bound over choices of prime labels and clear their nonconstant signed coordinates to the zero-contrast class. For p with weight w, the ratio of the given pattern probability to the zero-contrast probability is (p−1)^(k−w)/[(p−1)^k+1]≤C_k p^(-w). For each ordered set of distinct labels, finite product probability gives this clearing identity before the restriction that the cleared labels be zero is dropped. After summation, all possible insertions are integrated against the same unconditioned S law.

Given any cleared background, let V be the matrix of the chosen contrast columns. The original near-zero test restricts V times the vector of log(1−1/p_i) to a translate of a box of side O(h). A left inverse of V has norm bounded in terms of k alone, since there are only finitely many possible independent pattern matrices. Each log(1−1/p_i) therefore lies in an interval of length O_k(h). On the ith dyad its derivative in the prime variable is comparable to 1/U_i². At most O_k(1+hU_i²) integers can occur. This also covers labels from overlapping dyads; dropping distinctness in the resulting upper bound only enlarges the count. The prior event probability is at most

    C_k ∏_i U_i^(-w(v_i)) (1+hU_i²).

Minus its log is at least H times the proposed sum of weights, up to O_k(1), on replacing true primes by their dyadic representatives. No assumption about primes in short intervals enters this estimate.

Let L denote the event all contrast logs are at most C h in absolute value. For sufficiently large fixed C, Q(L^c)=O_k(1/H) by the single-sample truncation estimates. On L with positive excess in (1), label each outcome by patterns and dyads of a maximizing collection, breaking ties deterministically. Rank is at most k−1, hence the number of labels is O_k((1+H)^(k−1)). If a label has probability δ, restriction to it has full-prefix divergence at most kH+O_k(1)+log(1/δ): the original event in k full samples has prior probability comparable to h^k, and conditioning further costs log(1/δ). Its S-marginal divergence is at least the negative log of the prior event just bounded. Apply the preceding conditional-prior identity within each label and replace log φ(G) by log G at bounded cost. After weighting by δ and summing, label entropy costs O_k(log H), and the weighted conditional G entropies are bounded by H_Q(G) (include the complementary label). On L^c separate the positive part of k log G−kH, use nonnegative S divergence, and bound its remaining Λ contribution by O_k(H Q(L^c)) since Λ≤k(k−1). This proves the last line of (1).

## Independent macroscopic prime locations

Fix c<a<1. The conditional prime exponent process on [a,1] converges to a Poisson process of intensity dt/t, by [the earlier W28 conditional prime theorem](https://api.github.com/repos/tharunekam/math-work/git/blobs/e342fdcc071b376ce7fb7de46fe0d52f93bb8415). The same result holds jointly for the k independent samples. Independent limiting processes have no coincident points almost surely, and their endpoint boundaries are null. By finite point process convergence, the chance of any exactly shared prime in this compact band tends to zero (exclude a collision within δ and then let δ↓0).

For sample i take the largest attainable 1−t_p in this band, or zero when empty. Its limit W_i has P(W_i>s)=1−a/(1−s) for 0≤s≤1−a. Each chosen prime is private to its sample with probability tending to one. Any k−1 of the k contrast vectors from the singleton coordinate patterns are independent. The sum of the k−1 largest W_i therefore bounds the limiting expected Λ from below. Integrating its tail count gives ∫_a^1 [k(1−a/t)−(1−a/t)^k]dt. Let a↓c and apply (1).

Finally E_Q log G=∑ q_p^k log p exactly. On q_p≥1−ε, q_p^k≥(1−ε)^k. Take the stated limsup, send ε↓0 for each fixed k and only then send k→∞. Dominated convergence gives A_k(c)/k→∫_c^1(1−c/t)dt=1−c+c log c, proving (2). For the cubic value of A_k an expansion and direct integration gives the formula above.

The earlier two-copy signed result is exactly the k=2 specialization. The multicolumn clearing, weight of nonconstant shared patterns and near-certain-prime bound are separate from the earlier unsigned product and stopped-process information. A conditional law with many diffuse private labels can satisfy these constraints; the original Erdős problem remains open.
