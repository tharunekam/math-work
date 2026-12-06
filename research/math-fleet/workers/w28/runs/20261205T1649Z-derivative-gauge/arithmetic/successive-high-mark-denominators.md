# Successive high marks in a finite Euler window

This extends the square-root divisibility estimate in e0380adb8586e022118228a1512858f71482f098 to several marked primes and to real centers satisfying a separation condition. Put R_n=φ(n)/n for squarefree n and let the ordinary prefix through H select independent primes with probability 1/p.

Suppose x∈(0,1) satisfies |R_e−x|≥c/[e log(2e)] for all squarefree e, and fix C>0, an integer k≥1 and ε,σ>0. Let q₁>⋯>q_k be the largest k selected primes when they exist. After deleting the first j primes write the resulting Euler ratio as c_j/d_j in lowest terms; c₀/d₀ is the original ratio. Set h_j=gcd(c_{j−1},q_j−1). For some η>0, the probability of

    |c₀/d₀−x|≤C/H,   q_k≥H^(2/3+σ),   some h_j≤q_j^(1/2−ε)

is O(H^(−1−η)). A fixed nonattained rational automatically satisfies the separation condition. At such a rational, outside the same exceptional set,

    d₀ ≫ q_k ∏_{j=1}^k q_j^(1/2−ε).

At a real x as above one still has d₀≥∏ h_j.

## The one-prime bound at a separated real center

In the proof of (1) in the cited note, for the ordered prefix u≤L=Q^(1/2)H^(−δ) replace the rational lower bound by c/[u log(2u)]. The term C'/Q is still at most half this lower bound, uniformly for u≤L when Q is a fixed positive power of H. The induction becomes p_next≤Δu with Δ=O_x(n_H log H), where n_H=ceil(3 log H/log log H). If z itself were at most L, its distance from x would likewise exceed C'/Q. All other estimates in (1) and (2) are unchanged except by powers of log H. This proves the one-prime assertion for real x satisfying the stated separation.

For completeness any real point of bounded symmetric upper density for the full Euler law has this separation. If x=R_e, imposing the exact support e up to P≥P⁺(e) has probability V(P)/φ(e)≫1/[e log(2P)], where V(P)=∏_{p≤P}(1−1/p) and we use Mertens' product theorem. Given this event, the expected decrease from R_e is ≤∑_{p>P}1/p²≤2/P. At least half its mass then lies within 4/P of x, contrary to bounded upper density as P→∞. If r=|R_e−x|>0 is small, take P=max(P⁺(e),ceil(4/r)). At least half the cylinder then lies within 2r of x, so r≳1/[e log(2e/r)]. This implies r≳1/[e log(2e)]: the function r↦r log(2e/r) is increasing for small r, and at r=A/[e log(2e)] the quantity e r log(2e/r) is at most a constant times A(1+|log A|), uniformly in e. Take fixed A sufficiently small. Other r and the finitely many bounded e are immediate. In particular finite ordinary derivatives satisfy the separation condition.

## Transferring an exceptional set after one deletion

Write P_T for the ordinary Euler prefix law through T. Fix a dyad Q≤q<2Q with Q≤T and Q≥√T up to a fixed constant. For any set B of remaining squarefree labels supported up to 2Q,

    T P_T(|R_m−x|≤C'/T, q=P⁺(m) in the dyad, m/q∈B)
       ≪_{x,C'} Q P_{2Q}(B).

Indeed for fixed z=m/q a parent q gives the weight ratio P_T(qz)/P_{2Q}(z)=V(T)/[(q−1)V(2Q)]. The product ratio is bounded even when T<2Q, since ∏_{T<n≤2T}(1−1/n)^(-1) is bounded. The preimage of the window under q↦R_z(1−1/q) has length O(Q²/T) when nonempty. Summing at most O(1+Q²/T) admissible integers and multiplying by T gives O(T/Q+Q)=O(Q). If the parent is in its window then |R_z−x|≪1/Q; thus one can impose a window of the same form at the new cutoff 2Q, with an enlarged fixed constant.

Apply this bound successively to the dyads of q₁,…,q_{j−1} and apply the preceding one-prime bound at cutoff 2Q_{j−1}. The high-prime hypothesis gives Q_i≥H^(2/3+σ)/2; for all sufficiently large H this is larger than (2Q_{i−1})^(2/3+σ/2), and also than a constant times its square root. The constants in the transferred windows depend only on the fixed number k, initial C and x. There are O((log H)^k) dyad tuples, and the final negative power of the new cutoff is a negative power of H. A union bound over the k positions proves the assertion. The result allows the actual largest primes to range anywhere within the high band.

Finally d_{j−1}=d_j q_j h_j/(q_j−1)≥d_j h_j, by writing the fraction after deletion in lowest terms. At a nonattained rational a/b the final ratio lies within O(1/q_k) of x while |c_k/d_k−a/b|≥1/(bd_k). Thus d_k≫q_k. Multiplying the identities proves the stated lower bound. This controls a fixed number of successive high marks; it does not assert estimates uniform in a growing k, or determine any full derivative.
