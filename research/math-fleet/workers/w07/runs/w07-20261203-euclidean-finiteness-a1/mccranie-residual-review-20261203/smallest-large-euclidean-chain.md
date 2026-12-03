# Three Euclidean divisions in the smallest-prime, large-r branch

Let odd k≥3 and primes q<p<r satisfy kσ(n)=(k+1)n+k−1 at
n=q⁹p⁴r², with r>q². Write N=k+1, h=q−N, A=N(q−1), B=kq,
ℓ=hp−A, d=A(p−1)−ℓr, F=1+p+⋯+p⁴, and

    G=Ap⁴−[ℓ(p³+p²+p+1)+h]r,    E=h²−(p+2)ℓd.

Then the following are ordinary Euclidean divisions with *strictly
positive* remainders:

    p = ⌊A/h⌋+1,            ℓ = (−A) mod h,
    (p+2)d = ⌊h²/ℓ⌋,        E = h² mod ℓ,
    ℓd = ⌊h²/(p+2)⌋,        E = h² mod (p+2).

In particular, for fixed k,q the integers p,ℓ,d are determined in
that order. Then ℓr=A(p−1)−d determines r. This gives a necessary
test on the two original inputs k,q; primality, the order, and the
original equation still need to be imposed. In terms of
s=gcd(k,q−1), the branch with **ℓ≤2s² is impossible for every q**.

## Exact identity

The [established bounds](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/smallest-four-two-remainder.md)
include q≥1024, A>q²/5, g<r, and Gr²=BF+g(r−1), where g is the
positive Euler defect. All of h,ℓ,d and G are positive odd integers.
As A=hp−ℓ and B=h(p−1)−ℓ, expansion of their definitions gives

    E p(p−1) = ℓd(3p+1)+dh+hℓ(2p−1)−ℓ²−ℓG.                 (1)

The [nearest-integer result](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/smallest-large-coupled-remainders.md)
implies ℓd<AB(p−1)/p⁴+1/20<h²/p+1/20. Since 1≤h<p,
h−h²/p=h(p−h)/p≥(p−1)/p>1/20. Thus ℓ≤ℓd<h. From
h(p+q−1)=q(q−1)+ℓ and p≥q+2 we obtain
h(p+q−2)<q(q−1), hence 2h<q−1. In particular

    h/p<1/2,     ℓd<p/4+1/20,     ℓ/h<11/20.                 (2)

## The strict interval for E

Since d<p/3 and ℓ<h, one has

    ℓr=(hp−ℓ)(p−1)−d>h(p−1)²−p/3>(9/10)hp².

For the last inequality use p≥1024, h≥1. Therefore, using B<hp,
F<(5/4)p⁴, and g<r,

    G < BF/r²+1 < (125/81)(ℓ/h)²hp+1 < hp.

Indeed (125/81)(11/20)²<1/2 and hp>2. Formula (1) now gives E>0,
since h(2p−1)−ℓ−G>h(p−1)−ℓ>0.

For the upper bound, (2) implies ℓd/(p−1)<251/1000. Dropping
the last two terms of (1) and using h<p/2 gives

    E < (251/1000)(3+1/p) + 251/(2000ℓ) + ℓ + ℓ/[2(p−1)].

The first term is below 754/1000. If ℓ=1, the remaining excess
over ℓ is below 251/2000+1/2000. If ℓ≥3, it is below
251/6000+251/2000, since ℓ≤ℓd. In either case E<ℓ+1.
As E is even and ℓ is odd, it follows that **0<E<ℓ<h<p+2**.
All three Euclidean divisions in the statement follow.

Finally gcd(h,ℓ)=gcd(h,A)=gcd(h,B)=gcd(k,q−1)=s. Here
B=kq and 0<h<q with prime q. The same s divides d by its
definition, whence s² divides E. Because s is odd, 2s² divides
the positive even integer E. This proves 2s²≤E<ℓ.

The divisions do not by themselves construct a descent among
hyperperfect solutions. For example, replacing the positive odd
remainder ℓ by the new remainder E would already violate the
required parity. An argument that excludes arbitrarily growing ℓ
would require another relation or a transformation preserving the
prime and Euler constraints. [Symbolic identity and constant checks](check_smallest_euclidean.py)
