# Pointwise replacement bounds for mesoscopic prime labels and unusually close prefixes

Use the ordinary Euler law and the notation of the companion signed moving-prime manuscript. Let 30/43<l<u<1, h tend to 0, and let J=x+hI for a fixed nonempty bounded interval I and x in (0,1). Write J' for a fixed enlargement x+h[-C,C], with sufficiently large C, and L_p=h p^2. Constants below can depend on l,u,I,x. Assume mu(J) is bounded below by a positive constant times h and mu(J')=O(h) when passing to the posterior Q_h=P(.|R in J). These assumptions hold if the ordinary distribution has finite positive derivative at x. Each estimate before this passage is valid with the actual respective masses, without a derivative assumption.

For every p between h^(-l) and h^(-u), the reservoir p<q<=p+L_p contains at least c L_p/log p primes. The exponent margin 2-1/l>17/30 lets one apply Guth–Maynard Corollary 1.3. Subdivide if necessary for its upper length cap as in the companion proof. Here all q/p=1+O(hp)=1+o(1); swapping one marked p to a vacant q alters |R| by O(h) and the probability ratio of the two finite words is (q-1)/(p-1)=O(1) in the direction original over replacement. All finite-word counts below can be integrated conditionally on the exterior bits.

## Any finite prescribed selection

Fix k,A and distinct predetermined primes p_1,...,p_k in this band. Then

     Q_h(all p_i marked) << product_i (log p_i)/(h p_i^2) + O(h^A).              (3)

Each of the k reservoirs has expected mark count at most O(hp_i)=O(h^(1-u)) by counting even all integers. For a fixed sufficiently large integer K=K(A,u,k), the probability that one contains more than K marks is O(h^(A+1)), by the factorial moment bound for independent Bernoulli variables. On the other paths, sequentially choose for each p_i a distinct vacant replacement q_i in its reservoir, different from every original p_j. This gives at least c_k product_i L_{p_i}/log p_i choices even for overlapping reservoirs. Count ordered tuples with multiplicity. The output lies in J' and a given output has at most (K+k)^k preimages including the ordered data: each reservoir originally held at most K marks and now holds at most K+k. The swap ratio is bounded even when the reservoirs intersect. This proves the numerator bound O(mu(J') product_i log(p_i)/L_{p_i})+O(h^(A+1)) and hence (3).

## Arbitrary prediction from the ordered prefix

For a function T_h of the finite word of selected primes strictly before p (and of h,x, with no separate dependence on p), and fixed 0<eps<1, the conditional probability that there exists ANY marked p in the band satisfying

     |p-T_h(prefix before p)| <= L_p^(1-eps)

is O(H^3 h^(eps(2l-1)))+O(h^A), with H=log(1/h). In particular the estimate is uniform over the prediction. The same bound holds if T_h also uses all bits above the cutoff Y=2h^(-u). There are at most K=ceil(C_A H/log H) marks below Y outside an event of ordinary probability O(h^(A+1)), because their count has mean O(log H). Remove that event. From each bad input choose a violating p by a fixed rule, change it to every vacant q in the reservoir, and assign each edge weight 1/(reservoir size). Less than K sites are excluded from a reservoir of polynomially growing size, so the total outgoing weight is at least 1/2. For a fixed output there are at most K candidates for marked q below Y. With q removed and the remaining mask fixed, the possible p have p~q, q-p=O(L_q); in their order the remaining mask gives at most K+1 distinct strictly-earlier prefixes. For each such prefix there are O(1+L_q^(1-eps)) possible integer p. Each edge has weight O(log q/L_q). The input/output density ratios are bounded, the exterior is fixed, and every successful output belongs to J'. Dividing by mu(J) gives the asserted bound. The simple count also applies to several predicted values per prefix by multiplying by their maximum number.

## Unusually close actual prefixes, with no loss when summing over the entire band

Write R_{<=p} for the ratio of the actual finite selected prefix through p. For arbitrary 0<=eta<=1 there is a delta>0 depending only on the fixed exponent band such that

     Q_h(exists a marked p in the band with |R_{<=p}-x| <= eta h)
             << eta+h^delta.                                                     (4)

No prescribed denominator, rank or parent-height cut enters (4). Any such p is the last selected prime through Y=2h^(-u): another mark r<=Y would reduce R_{<=p} by at least R_{<=p}/Y, which is >> h since x>0 and u<1. This contradicts R in J, by monotonicity. In particular every forward reservoir is empty and every replacement q is the uniquely identified largest mark through Y in the output. For that output remove q and let s be the product ratio of its remaining prefix through Y. Every valid predecessor has the same s and satisfies |s(1-1/p)-x|<=eta h. It has q-p=O(L_q) and p~q, and s>=x/2 for small h. On [q-O(L_q),q] the derivative of s(1-1/p) is comparable to 1/q^2. Thus all possible p lie in one interval of length O(eta L_q), including the case eta=0. Extend this interval to length C(eta+h^delta)L_q if needed. Choose delta>0 so small that 2-(1+delta)/l>17/30. Uniform short-interval prime counting gives at most O((eta+h^delta)L_q/log q) inverse primes (subdivide long intervals). Forward degree is at least c L_q/log q. Sending reciprocal-degree weight from each input, the total incoming weight for every output is O(eta+h^delta). The swap ratio and J' comparison prove (4). Equivalently the unconditioned mass of this event intersected with J is O((eta+h^delta)mu(J')). The same proof works around a shifted prefix center x+c h with c bounded, without changing the true window J. This yields a uniform upper density at the h scale for these prefix locations.

The estimates control labels and terminal alignment in this exponent band. They do not force a conditioned path to possess any such mark. The companion signed theorem measures all paths that do possess a colored one.
