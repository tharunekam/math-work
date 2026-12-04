# Full norm fibers when a CM field contains a small-denominator rotation

Ordinary proof. This is uniform for bounded archimedean house as the CM degree grows. It bounds actual integral representations, including nonprincipal split-prime allocations in the upper count. It is not a proof of the planar little-o target, and subexponential is not the same as bounded.

## Hypothesis and result

Let K_i/F_i be quadratic CM with [F_i:Q]=d_i tending to infinity. Assume a nontorsion gamma_i in K_i has gamma_i * bar(gamma_i)=1. Let H_i be the absolute norm of its integral denominator ideal in lowest terms, and h_i=log H_i. Assume h_i=o(d_i). All conjugates of gamma_i have absolute value one; its numerator and denominator ideals have equal absolute norm H_i. These hypotheses concern a single available rotation in each field, not the difference being represented.

Fix S>=1. Uniformly over all nonzero x in O_K with all conjugate moduli <=S, the number of integral y satisfying y*bar(y)=x*bar(x) is exp(o(d)). Here and below the little-o is an upper bound on the logarithm divided by d; a lower-bound asymptotic is not asserted. No restriction on the class number, root discriminant, or how a difference was obtained is needed. A fixed rational ambient denominator D can be cleared, replacing S by DS. A growing denominator is not covered by this modification.

If h<=C d^(1-delta) for some fixed C and 0<delta<=1, then the logarithm of the representation count is O_{S,C,delta}(d/log log d). In particular the hypothesis applies when even one split prime ideal of bounded absolute norm has a principal generator: the quotient of it by its conjugate gives a nontorsion gamma with bounded h.

## The supply of primes at every fixed norm

Write s_q(K) for the number of K-primes of absolute norm q=p^f. At most 2h/log 2 primes divide the numerator or denominator of gamma. At each of the other primes Q of norm q, Fermat's theorem in the residue field gives gamma^(q-1)=1 mod Q. If z=1 mod Q, then z^p-1=(z-1)(1+...+z^(p-1)), and its second factor vanishes mod Q, including in the ramified and characteristic-two cases. It follows that
```
v_Q(gamma^((q-1)p^k)-1) >= k+1 .
```
The element on the left is nonzero since gamma is nontorsion. For m=(q-1)p^k its pole orders are exactly m times the pole orders of gamma. All archimedean absolute values of gamma^m-1 are <=2. The norm of its numerator ideal is consequently <=2^(2d) exp(mh). Hence for every k>=0,
```
(s_q - 2h/log 2)(k+1) log q <= 2d log 2 + (q-1)p^k h.        (1)
```
Negative left sides pose no difficulty. With q and k fixed, divide by d and pass to a limsup; the h/d terms vanish. Now let k tend to infinity. Thus s_q=o(d) for each fixed q. This extends the one-principal-norm-two-prime argument from the finite-window note to all bounded prime norms and sublinear logarithmic denominators.

## The complete integral fiber

Put alpha=x bar(x). For a split F-prime p of norm q, write e_p=v_p(alpha). The number of integral ideal lifts of (alpha) is at most the product of (1+e_p) over split primes. The inert/ramified local lift is forced whenever possible. For each principal lift, two generators of exact norm alpha differ by a norm-one unit, hence by a root of unity. Thus the integral fiber is at most w_K times this full product. This upper bound counts every actual integral representation, whether or not a simple principal generator is known at the split primes. The elementary w_K<=8d² is enough here.

The logarithmic budget is
```
sum_p e_p log q <= log |N_{K/Q} x| <= 2d log S .
```
For each fixed B, the number r of split F-primes with q<=B is o(d), because each supplies two K-primes of the same norm and only finitely many q occur. AM-GM or concavity gives
```
sum_{q<=B} log(1+e_p) <= r log(1+ 2d log S/(r log 2)) = o(d),
```
with zero sum when r=0. For q>B, log(1+e)<=e log 2 gives total <=2d log S log 2/log B. Take the degree limit first and then B to infinity. The torsion factor has log w_K=O(log d). This proves the claimed subexponential bound, including S=1.

## Quantitative version

For large d take B=sqrt(log d), and for every q=p^f<=B choose k=floor(delta log d/(4 log p)). Then (k+1)log q >= delta log d/4, and
```
(q-1)p^k h <= B C d^(1-3delta/4)=o(d).
```
Equation (1) gives s_q=O_{C,delta}(d/log d) uniformly for q<=B; the exceptional-prime term O(d^(1-delta)) is absorbed. Summing even over all integers <=B bounds the total number of small split primes by O(d/sqrt(log d)). Their log divisor product is O_{S,C,delta}(d log log d/sqrt(log d)) by the preceding concavity argument. The large-prime term is O_S(d/log log d). This proves the stated rate.

## Consequence and limits

For balanced sets in a fixed-house window, any fixed opposing pin has at most exp(o(d)) points on any one distance circle under these assumptions; the norm in F is determined by its value in the physical embedding. The full palette is therefore at least n/exp(o(d)). More directly, a mechanism requiring exponentially many exact integral norm representatives at one bounded-house value cannot operate in a field family admitting this small rotation. The bound does not exclude the much smaller gain sqrt(log n) relevant to the root; it does not establish either the root or its negation. Fields with no nontorsion rotation of sublinear logarithmic denominator are outside the hypothesis.

Independent review accepted (1), the denominator exponent, the successive valuation improvement at ramified primes, both limiting arguments, and the stated quantitative cutoff. The arguments need only the fundamental degree identity, ideal factorization, the elementary CM roots-of-unity bound, and the estimates displayed here.
