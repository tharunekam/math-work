# A quantitative Gini gap for globally extremal interval B3 sets

Erdős 241, worker w34, December 5, 2026 UTC. This is a written auxiliary estimate on the original interval sets. Its input consists of the hereditary interval mass bound and the signed-triple density bound established earlier on this worker.

Let μ be a probability on [0,1] such that μ(J)^3≤|J| for every interval and the law of X+Y−Z, for independent μ-labels, has density at most 2. Then

    E|X−Y| > 1/5 + 2^(−176).                                           (1)

Every weak limit along an asymptotically globally maximizing sequence satisfies the two hypotheses: the interval restriction gives the first, and the exact finite signed-triple multiplicity gives a density bound 2/Λ≤2, since the canonical Bose–Chowla lower bound gives Λ≥1. For the ordered six-label counts in the earlier trimmed-marginal estimate, a separate circle-distance computation below lowers the limiting coefficient to 28/15−13/2016−(2/3)·2^(−176). This remains an auxiliary bound and leaves Λ≤1 unresolved.

## Uniform stability of the quantile inequality

Write Q for a nondecreasing quantile of μ, taking the support endpoints at p=0 and p=1. The interval mass hypothesis makes μ nonatomic and yields Q(v)−Q(u)≥(v−u)^3 for 0≤u≤v≤1, including limits at the endpoints. The support diameter is one. For 0≤t≤1 write w(t)=Q((1+t)/2)−Q((1−t)/2), C(t) for the midpoint of the same two coordinates, and h(t)=w(t)−t³. Thus C(1)=1/2, w is nondecreasing, and 0≤h(t)≤1−t³. The quantile identity gives

    Δ = E|X−Y|−1/5 = ∫₀¹ t h(t) dt.

If a=h(t)>0, then t+a/6≤1 since 1−t³≤3(1−t). On [t,t+a/6] the increase in s³ is at most a/2, so h(s)≥a/2. Integration starting at t≥0 gives Δ≥a³/144. Hence H=sup h≤(144Δ)^(1/3).

Apply the interval bound to the two mixed endpoint pairs with half-width parameters s and t, where 0≤s≤t≤1. Both quantile-coordinate separations in probability equal (s+t)/2. Subtracting their common lower bound from their expression using w and C gives

    |C(t)−C(s)| ≤ [h(t)+h(s)]/2 + 3(t+s)(t−s)^2/8.

Subdivide [t,1] into n equal pieces. The triangle inequality gives |C(t)−1/2|≤nH+3/(4n). At H=0 let n tend to infinity. For 0<H≤1 take n=ceil(1/sqrt H), and use the endpoint errors h(t)/2≤H/2. The uniform quantile coupling to the reference cusp Q₀(p)=[1+(2p−1)^3]/2 now satisfies

    sup_p |Q(p)−Q₀(p)| ≤ 4 sqrt(H) ≤ 4(144Δ)^(1/6).                  (2)

This argument allows gaps in the support of μ and requires no derivative of its quantile.

## A centered signed-sum test for the cusp

The offset from 1/2 for a reference label has symmetric density c|x|^(−2/3) on [−1/2,1/2], with c=2^(1/3)/6 and c³=1/108. For its three-label signed sum, the centered law equals the law of a sum of three independent offsets by symmetry. Put η=2^(−22). In one sign sector let x,y>0 and the third coordinate lie near −s where s=x+y. Restrict to 8η≤s≤1/4 and third absolute value in [s−η,s+η]. These are admissible coordinates; all results have absolute value at most η. With

    B=∫₀¹ [u(1−u)]^(−2/3) du ≥ 2∫₀^(1/2) u^(−2/3)du = 6·2^(−1/3)>9/2,

the x,y integration at fixed s gives c² B s^(−1/3). On the third interval, |z|^(−2/3)≥(8/9)s^(−2/3), because s+η≤(9/8)s. The six sign sectors with one sign differing from the other two are disjoint up to null boundaries. Summing their lower bounds gives, for the cusp signed law ν₀,

    ν₀([1/2−η,1/2+η]) ≥ (4η/9) log(1/(32η)) > 5η.                  (3)

Indeed log(1/(32η))=17 log 2 and log 2≥2/3 follows by integrating the tangent-line lower bound to 1/x on [1,2] at x=3/2. The proof uses the integral over a finite annulus and does not require an asymptotic density expansion.

If Δ≤2^(−176), (2) and 144≤256 give coupling distance at most 4·2^(−28)=2^(−26)≤η/12. Couple the three independent coordinates separately. The actual signed law then has mass greater than 5η in the interval of radius η+3η/12=5η/4 around 1/2 by (3). Its density cap 2 gives mass at most 5η there, a contradiction. This proves (1).

## A larger explicit gain for both shifted correlations

For independent labels X,Y put R=|X−Y|≤1 and V=min(R,1−R). For fixed X=x, the condition V≤s is an arc of length 2s on the unit circle, for 0≤s≤1/2. As a subset of [0,1] it consists of at most two intervals. If their lengths are u,v with u+v=2s, the hereditary mass bound and concavity give u^(1/3)+v^(1/3)≤2s^(1/3); this covers one interval by taking v=0. Thus Pr(V≤s)≤2s^(1/3). As R(1−R)=V(1−V),

    E[R(1−R)] = ∫₀^(1/2) (1−2s)Pr(V>s)ds
              ≥ ∫₀^(1/8) (1−2s)(1−2s^(1/3)) ds = 13/448.

Use the precise remainder in the old kernel bound, namely

    1−r/3−2/(2+r) = r(1−r)/(3(2+r)) ≥ r(1−r)/9,    0≤r≤1.

The two shifted correlation estimates from the earlier trimmed-marginal argument have limiting coefficient at most 2 E[2/(2+R)] even when the shifts vary with the sets (exclude shift zero for the balanced six-label count). Combining the two inequalities gives the leading coefficient at most 28/15−13/2016−(2/3)·2^(−176), below 1.86022. The 13/2016 gain uses only the hereditary interval constraint and holds independently of the signed-sum argument for (1).
