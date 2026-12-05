# Classification of power permutations with an antipodal pair in cubic support

Let K=GF(Q) for Q=2^m, m≥4, and let L=GF(Q²). Write N(x)=x x^Q. For 0≤k<m, consider the power

    f(x)=x N(x)^(2^k),       d=1+2^k(Q+1).

Among these exponents the only differentially 4-uniform permutations are k=0 for odd m, and k=m/2 for m≡2 modulo four. The latter is the Bracken–Leander family. Every cubic monomial whose binary support contains an antipodal pair is brought to this form by a Frobenius rotation: rotate the lone bit to position zero and take k modulo m. The conclusion concerns this class of exponents and their compositional inverses.

## Fixed relative-trace slices

Put σ(x)=x^(2^k), let ρ=σ⁻¹, and denote absolute trace on K by tr. The normalized derivative D=f(x+1)+f(x), at a point of relative trace B=x+x^Q, satisfies

    D=N(x)^σ+(x+1)(B+1)^σ,
    D+D^Q=B(B+1)^σ=B^(2^k+1)+B.

Changing x by A∈K changes only the K-valued component, by the additive map

    L_B(A)=A^(2·2^k)+B^σ A^σ+(B+1)^σ A.

Every B occurs, with exactly Q inputs. In each occupied full-output slot it contributes |ker L_B| inputs. Translation ensures 0 and 1 belong to every kernel.

Suppose first gcd(k,m)=1. The real images for every two distinct B,C having the same nonzero projected output are transverse: their sum equals K. Indeed if w≠0 trace-annihilated both images, it would annihilate the image of their difference s^σ(A^σ+A), s=B+C. The latter parenthesis runs over the whole trace-zero hyperplane; hence w=s^(-σ). Put v=B/s. The common projected output gives w=v^σ+v+1. The adjoint relation for L_B would be

    √(w^ρ)+w^ρ B+w(B+1)^σ=0.

Its terms reduce to √(1/s), v and v+1. Thus s=1 and v^σ=v; B,C are binary and have projected output zero, a contradiction. Consequently all translates of the two image spaces intersect, regardless of the actual constant part of each slice. If one slice has kernel size at least four, a shared full-output slot has at least six inputs.

For B≠0,1, set

    E=(1−2^(m−k))⁻¹ modulo Q−1,       U=((B+1)/B)^E.

This exponent exists since gcd(k,m)=1. To lie in a projected fiber with some second trace C is equivalent to tr(U)=0. Indeed set C=B+1/H. Equality of projected outputs is equivalent to (B^σ+1)H^σ+BH=1. Normalize H=hZ, where h^(σ−1)=B/(B+1)^σ. Then Z^σ+Z=1/(Bh)=U, since E=σ/(σ−1) in multiplicative exponent arithmetic. This equation is soluble precisely at absolute trace zero. Its solutions cannot give H=0.

## Subspaces forced by a proposed upper bound

Assume the full uniformity is at most four and 1≤k≤m−2 with gcd(k,m)=1. Then each kernel has exactly two or four elements. For each a outside GF(2), define

    B+1=(a²+a)/(a+a^ρ).

Its denominator is nonzero since the fixed field of ρ is binary. Substituting, or applying ρ to the relation L_B(a)=0, verifies that L_B(a)=0. This is the unique B for a. It depends only on {a,a+1}. Different pairs give different B: two such pairs, plus 0 and 1, would supply at least six elements of a binary vector space and hence at least eight. The value B=1 never occurs; B=0 occurs exactly for nonbinary a with a²=a^ρ, equivalently a^(2^(k+1))=a. At B=0 the kernel size is 2^gcd(k+1,m).

For every remaining pair the parameter

    U(a)=((a²+a)/(a²+a^ρ))^E

is nonzero and different from one. It determines B bijectively since Möbius inversion and the power E permute K outside 0,1. We have tr(U(a))=1. Otherwise the projected fiber has a second trace, and the transversality result supplies a full fiber of size at least six.

Remove GF(2), and also GF(4) when it lies in K. The remaining a are partitioned into sets of six under the transformations a↦a+1 and a↦1/a. Such an orbit consists of the three unordered pairs represented by a,1/a,1/(a+1); equality of any two pairs would force a∈GF(4). Direct substitution gives

    U(a+1)=U(a),    U(1/a)=U(a)/a,    U(1/(a+1))=U(a)/(a+1).

For example the ratio inside the power E is multiplied by a^(ρ−1) upon inversion, and E(ρ−1)=−1 modulo Q−1.

The three reciprocal parameters w=1/U(a), aw and (a+1)w sum to zero. Moreover (z^ρ+z)/z² has the same value at all three z. To compare w and aw it is enough to check

    w^(ρ−1)(a²+a^ρ)=a²+a,

which follows immediately from the defining formula for U. The argument with a+1 gives the third equality. Therefore, writing P(u)=u^(2−ρ)+u for u∈K*, the three parameters themselves have the same P-value, because P(1/z)=(z^ρ+z)/z². For each positive integer j their combined contribution to

    S_j = ∑_(u∈K*) tr(u) P(u)^j /u

vanishes.

## Contradiction at odd half-degree

Suppose m is odd. If gcd(k+1,m)>1 then the B=0 kernel already has at least eight elements. Otherwise B=0 never occurs among the (Q−2)/2 unordered pairs, and there is no GF(4). Their distinct parameters exhaust the Q/2−1 trace-one elements other than one. Since P(1)=0, the preceding triple cancellation forces S_j=0 for every j>0.

We exhibit j with S_j=1. Set

    M=Q−1,  H=Q/4,  e=m−k,  A=2^(e−2),  W=2^((2e−2) mod m),  j=H+A.

Here 2≤e≤m−1, 1≤A≤H/2, and W is a power of two at most 2H. Write ρ=2^e in exponent expressions. Expanding tr(u)=∑_(i=0)^(m−1) u^(2^i) and the two binary digits of j gives four terms indexed by l=0,A,H,A+H. A term contributes to the multiplicative-group sum precisely when

    2^i ≡ 1−j+l(ρ−1) modulo M.

This uses the sum over K* of its t-th powers, equal to one in characteristic two when M divides t and zero otherwise.

* At l=0 the reduced residue is 3H−A, strictly between 2H and 3H, hence no power of two.
* At l=H the residue is 2H, since Hρ≡A. Exactly one i contributes.
* At l=A a contribution would require W+1≡H+2A+2^i. Both sides force ordinary equality: the right side is at most Q and the left side lies between 2 and 2H+1, so their difference has absolute value less than Q−1. If W=1 equality is impossible. Otherwise parity forces 2^i=1, and W=H+2A can be a power of two only when 2A=H and W=2H. This means k=1, whereas then W=2^(m−4), a contradiction.
* At l=A+H a contribution would require W+1≡2H+A+2^i. The right side exceeds W+1 and differs by less than 2M, so ordinary equality after adding M on the left gives A+2^i=2H+W. Any 2^i≤H is too small. Taking 2^i=2H gives A=W, which would force e≡0 modulo m, impossible.

Therefore S_j=1, contradicting the necessary cancellation.

## Contradiction at even half-degree

Now suppose m is even. Since gcd(k,m)=1, k is odd. If gcd(k+1,m)>2, the B=0 kernel is already too large; otherwise this gcd is two. Precisely one nonbinary unordered pair gives B=0, namely GF(4) outside GF(2). Removing that pair leaves Q/2−2 distinct parameters among the Q/2 elements of absolute trace one. Their set, and its two-element complement in the trace-one set, are stable under squaring. Neither 0 nor 1 has trace one when m is even, so the two omitted elements must form a Frobenius orbit of size two, exactly GF(4) outside GF(2). If 4 divides m, both of these have trace zero and we already have a contradiction.

If m≡2 modulo four, denote the omitted elements by ω and ω². They both have absolute trace one. Since e=m−k is odd, ρ acts by squaring on this subfield. Thus P(ω)=1+ω=ω², and similarly for ω². In S_1 the trace-one triples cancel as above. The omitted terms give ω+ω²=1.

But expanding directly gives S_1=∑tr(u)+∑tr(u)u^(1−ρ)=0. The first sum vanishes since Q/2 is even. The second would have a contributing monomial only if 1+2^i≡ρ modulo Q−1. Here 4≤ρ≤Q/2 and 1+2^i≤1+Q/2<Q−1. No 1+2^i equals a power of two at least four. This proves the contradiction.

## Remaining indices and known positives

For g=gcd(k,m)≥2 with m/g≥3, the projected map B↦B(B+1)^σ has a fiber of at least 2^g+1 distinct traces. For an elementary construction choose a∈K outside the fixed field of σ². Put c=(σ²(a)+a)/(σ(a)+a), b=1+c, both nonzero. The GF(2^g)-linear operator z↦σ²(z)+cσ(z)+bz vanishes on the span of 1,a. Each line of this plane gives a distinct Z=σ(z)/z satisfying Zσ(Z)+cZ+b=0. Upon scaling Z by the nonzero solution of σ(s)=c the equation becomes Bσ(B)+B=t for a common nonzero t. Thus (2^g+1)Q inputs lie above only Q full outputs. Some even full fiber has size at least 2^g+2≥6.

If m/g=2 and k>0, then k=m/2. Set J=2^k. Multiplying the exponent by J modulo J⁴−1 gives 1+J+J². For k odd this is the known differentially 4-uniform Bracken–Leander permutation; for k even the exponent is divisible by three.

For k=m−1 the restriction to K is x↦x², giving a constant derivative on all Q subfield inputs. For k=0 the exponent Q+2 rotates to the Gold exponent 1+2^(m−1). When m is odd it is a permutation of uniformity 2^gcd(m−1,2m)=4. For even m it is divisible by three.

The statements about the two positive classical families are already handled by the inherited all-degree lower-bound results. Restrictions to subfields and inversion of a permutation preserve the exclusions in the usual way. The general classification of arbitrary power exponents, including cubic support with no antipodal pair, remains open.
