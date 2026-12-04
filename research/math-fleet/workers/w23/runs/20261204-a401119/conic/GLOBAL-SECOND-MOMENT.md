# The full second differential moment of the norm-plus-eight monomial

Let m>0 with 3 not dividing m, q=2^m, K=GF(q), E=GF(q^2). Put
D(x)=(x+1)^(q+9)+x^(q+9) for x in E and d(b)=#{x:D(x)=b}.
Then

    sum_b d(b)^2 = 4 q^2                    if m is odd,
                   4 q^2 - 6 q               if m is even.

This counts actual equal-output pairs throughout E, including pairs in different base-field trace slices. It is an ordinary mathematical derivation and finite arithmetic replay, not a Lean receipt or full A401119 proof.

## Equal trace directions

Set T=x+x^q. Each T in K occurs on a size-q affine line. Set N=x*x^q. Direct expansion gives D(x)=(T+1)x^8+N+(T+1); thus Tr_E/K(D(x))=(T+1)T^8. Within a given T-line, after choosing an origin, the variation of D is the additive K-valued binary-linear map A_T(h)=(T+1)h^8+h^2+Th, for h in K.

Write G(T)=(T+1)T^8. For an ordered pair of distinct T,S satisfying G(T)=G(S), put d=T+S, u=T/d. Expanding G(T)+G(S) gives T^8=(T+d+1)d^7. Substituting T=u*d yields d^(-1)=u^8+u+1. Conversely every u with nonzero denominator gives exactly one ordered pair, with d=(u^8+u+1)^(-1), T=u*d, S=T+d. Since gcd(3,m)=1, h->h^8 generates the Galois group of K over GF(2); its fixed field is GF(2), and the image of h^8+h is the absolute-trace-zero hyperplane. The number B of ordered pairs is q if m is odd and q-2 if m is even. The two with G(T)=G(S)=0 are exactly (0,1) and (1,0).

## Images of distinct slice maps

Write tr for the absolute trace K->GF(2). A character multiplier y annihilates A_T(K) iff tr(y A_T(h))=0 for every h. Raise the summand to the eighth power before taking the trace and use the invariance of tr under every Frobenius: this gives
tr(y A_T(h))=tr((y(T+1)+y^4+y^8*T^8)*h^8).
The binary trace pairing is nondegenerate. Hence the condition is equivalent to
    y(T+1)+y^4+y^8 T^8=0.
In particular, for nonzero y annihilating both A_T and A_S at distinct T,S, subtract the conditions to get (y*d)^7=1. Since gcd(7,q-1)=1, y=1/d. Substitution into the criterion and multiplication by d^8 gives
    (T+1)d^7 + d^4 + T^8 = 0.
Using the equal-G equation gives d^8+d^4=0, whence d=1. Then T^8=T, implying T is 0 or 1. Thus for every nonexceptional ordered equal-G pair the shared annihilator is zero, so A_T(K)+A_S(K)=K. For such a pair the binary linear map K^2->K, (h,k)->A_T(h)+A_S(k), is surjective and has kernel of size q. Since the two derivative origins have equal relative trace, their difference lies in K, and precisely q ordered pairs in these slices have the same derivative.

At T=0 the origin 0 has D(0)=1, and A_0(K) is contained in the absolute-trace-zero hyperplane. At T=1 the derivative is N=x^2+x, of absolute trace one: the trace-one preimages x,x+1 lie over the irreducible quadratic X^2+X+N over K. Also A_1(h)=h^2+h has image the full absolute-trace-zero hyperplane. Thus all ordered cross-slice outputs are disjoint if m is even; if m is odd they contribute 2q ordered input pairs in each order (the binary map onto the hyperplane has 2q preimages).

## Diagonal contribution and total

For fixed T the number of ordered inputs in its slice sharing the derivative is q times |ker A_T|. Sum over T by switching the order: h=0 or 1 solves the kernel equation for all T. If h^8 differs from h, it has exactly one T as the equation is affine-linear with coefficient h^8+h. The hypothesis gcd(3,m)=1 implies 0 and 1 are the only h with h^8=h. Thus sum_T |ker A_T|=2q+(q-2)=3q-2.

The whole count is q(3q-2)+(B-2)q plus 4q for m odd and zero otherwise. This produces the displayed closed formula. No equal-output probability, random-coset assumption, or numerical extrapolation is used.

## Arithmetic verification

The exact integer replay uses carryless multiplication modulo the first irreducible polynomial in binary coefficient order at each full degree 2m; it exhausts all x in E and checks each equal-trace-slice intersection independently, as well as each whole derivative histogram. The fixed exponent is q+9 in every case; this is not a search over monomials.
Source e03159aabaa18726003e764bb757b5b3e7979edf; JSONL output 53e78294f40a9417e682ebf82933c70e26890c6c. The observed full moments for m=1,2,4,5,7,8 are 16, 40, 928, 4096, 65536, 260608, respectively; these agree at all six dimensions with the sign-sensitive formula. Kernel histograms for m=7 and 8 separately reproduce the exact H8 values 7 and 14 from packet 121. The finite replay is supporting evidence only.
