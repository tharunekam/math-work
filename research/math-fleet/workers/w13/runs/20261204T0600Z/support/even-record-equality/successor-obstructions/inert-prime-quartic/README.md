# Inert-prime weighted quartic successor obstruction

Scope: delegated W13 successor-obstructions support. Whole root remains open. This is a new ordinary proof with exact arithmetic replays, not a kernel-checked theorem or upstream submission. It strengthens the local unpushed quartic-twist checkpoint; it does not reproduce that archive byte-for-byte. The principal registry is not changed.

## Uniform bound including nonprimitive bases

Let D>0, x>0 even, b>0 odd, r=D*x^4, T=tau(r), n=r+T-2. Suppose j=T-2-4*D*b^4>0. Then m=n-j=r+4*D*b^4 is an actual proper successor of r. Write g=gcd(x/2,b), u=x/(2g), v=b/g. Here g,v are odd, gcd(u,v)=1. Define U=u^2+(u-v)^2 and V=u^2+(u+v)^2, with the differences interpreted in the integers. Then m=4*D*g^4*U*V by the Sophie Germain identity. Both U,V are odd, 1<=U<V, and U=1 if and only if u=v=1.

Let C be the part of D*g^4 supported on primes ell congruent to 3 mod 4, retaining their full exponents; let a=v_2(D). No such prime divides U or V: if ell divides a sum of two squares, both summands' bases must be divisible by ell. Indeed, otherwise their ratio gives a square root of -1 in the field of ell elements, impossible by Fermat's little theorem because (ell-1)/2 is odd. Applied to u and u±v this would contradict gcd(u,v)=1. Hence gcd(C,UV)=1 and both are odd. The integer 2^(a+2)*C*UV divides m, and its three factors are pairwise coprime. Thus by monotonicity and multiplicativity of tau,

    tau(m) >= (a+3)*tau(C)*tau(UV).

For U>1 the four divisors 1,U,V,UV are distinct even when U and V are not coprime; for U=1 we have V=5 and two divisors. Consequently the lower bound is 4*(a+3)*tau(C) except when u=v=1, where it is 2*(a+3)*tau(C). Whenever the relevant bound exceeds j+2, m+tau(m)>n+2 and the endpoint is not Good. This requires no coprimality of D with x or b, and no perfect-power assumption on r. For the prior unweighted quartic result with x>=4, even the degenerate reduced case is covered by the original unreduced factors 1,U0,V0,U0*V0 (U0>1). The weighted estimate cannot simply be asserted with coefficient four in the degenerate reduced case: D=1,x=6,b=3 gives m=1620, C=3^4, a=0, and tau(m)=30<60. The exact bound here is 30. This example tests the actual divisor inequality, not the root.

## A new infinite family beyond the preceding quartic bound

Set L=17*360360=6126120, phi(L)=1105920, H=200*L*phi(L)=1354999726080000. Let b=5031+H*h (h>=0) and e=(268*b^4-28)/200. For each h choose any prime p>max(67,b) with p congruent to 5234881 mod L. The residue is a unit; Dirichlet gives infinitely many choices. Define

    r=67*2^24*p^(4e), k=268*b^4+20, n=r+k.

Here e is a positive integer: at h=0 it equals 858463960636318, and b^4-b0^4 is a multiple of H, so e-e0 is a multiple of L*phi(L). As b is odd and p>b, gcd(2^6*p^e,b)=1. The prime exponents of r are 1,24,4e, and tau(r)=50*(4e+1)=k+2. Thus r is even, not a perfect power, and it is an exact attaining index of this proposed endpoint (not necessarily a record). The seed residue check gives 67*2^24*5234881^(4e0)+k0=0 mod L, where k0=171692792127263648. The congruence persists because e-e0 is a multiple of phi(L) and k-k0 is a multiple of L. Therefore L divides n and n is in residue zero mod 17. The concrete prime seed 11361001 has the stated residue and is prime by complete trial division.

The successor n-20 is r+268*b^4. For x=2^6*p^e and D=67, the inert part C is 67 (g=1), a=0, and U>1. Thus tau(n-20)>=4*3*2=24>22, so every member fails. The previous unweighted bound is only 12, insufficient at this shift. Gaps k grow without bound; the new proof is uniform in both h and the infinitely many p per h. No claim that any r is a strict record or that all endpoints in this residue class fail is made.

As L divides n, every paired-divisor test using divisors of L passes at every shift s>0: gcd(n-s,L) divides s, and 2*tau(s)<=s+2 (s=1 separately, all proper divisors of s>=2 at most floor(s/2)). Thus this construction demonstrates a failure beyond that finite paired-divisor abstraction.

## Verification boundary and next obligation

Two independent implementations check the identity, inert prime stripping, actual tau lower bound, degenerate edge, seed primality, period residue and exponent arithmetic. They agree on 15,360 bounded cases, 2,480 nonprimitive cases, 640 degenerate cases, 9,964 primitive-factor nondegenerate cases with a strictly stronger weight, and 5 period checks. The infinite results use the proofs above, not extrapolation from these samples. The Lean draft proves the finite divisor-cardinality and weighted transfer core from explicit coprimality and power-cardinality hypotheses; the number-theoretic inert-prime lemma and the full canonical statement are not claimed formalized. No local Lean/lake executable or Git network checkout was available. No independent subagent tool was available. Remaining: kernel-compile the draft and earlier pending bridges under the current pins; prove inert-prime stripping in Lean, then seek coverage of arbitrary r with no such short quartic-gap representation or construct a complete verified witness. No root proof, claim release or upstream submission.
