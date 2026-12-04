# Rigidity of the periods of a monomial derivative

Elementary ordinary result. Let K=GF(2^n), 0<d<2^n, and F(x)=x^d. Write I for the positions of ones in d. Define P as the additive periods of D₁F, i.e. those h for which F(x+1+h)+F(x+h)+F(x+1)+F(x)=0 for all x.

- If |I|=1, P=K.
- If I={i,j} with i<j, P is exactly GF(2^gcd(n,j−i)).
- If |I|≥3, P={0,1}. In particular a nonquadratic power whose nonempty derivative fibers all have four elements cannot have all those four-point affine planes parallel.

**Proof including the exact degree of the second difference.** The polynomial has degree at most d<|K|; it vanishes at every input iff it is zero. Write X^d as the product of X^{2^i} over i in I. For each nonempty set S⊆I the coefficient at degree d−sum_{i∈S}2^i in the second difference is
    prod_{i∈S}(1+h^{2^i}) + prod_{i∈S}h^{2^i} + 1 ;
different subsets give different degrees by uniqueness of binary digits. For |S|=1 the coefficient vanishes. For S={i,j} it is h^{2^i}+h^{2^j}. This proves the quadratic case, since Frobenius is injective and its (j−i)-th power fixes precisely the indicated finite subfield. If |I|≥3 then vanishing of the pair coefficients forces all h^{2^i}=a. Applying the formula to any triple then gives (1+a)^3+a^3+1=a+a²=0, so a is in GF(2), hence h is 0 or 1. Conversely 0 and 1 always are periods.

If h is outside {0,1} and i<j<k are the lowest three set positions, put A=2^i,B=2^j,C=2^k. The exact degree of the nonzero second difference is d−A−B if h^A≠h^B, d−A−C if h^A=h^B≠h^C, and d−A−B−C if all three coincide. In the last case the three lowest bits give the first nonzero coefficient: every larger bit exceeds A+B+C. Thus for any such h at least |K| minus this degree many inputs violate the alleged period. Scaling x gives the corresponding statement for every nonzero input difference.

**Alternative proof suited to formalization.** Write Z_d for the second-difference polynomial. Z_(2e)=Z_e² by Frobenius, and (Z_(2e+1))'=Z_(2e). Thus Z_d=0 implies Z_floor(d/2)=0, and the same holds after any number of binary shifts. Shift a word of weight ≥3 until only its three highest set positions remain and the lowest is at position zero. It suffices to check d=1+2^a+2^b with 0<a<b. Here Z_d is a linearized polynomial plus a constant. Its coefficients of X, X^(2^a), X^(2^b) are h^{2^a}+h^{2^b}, h+h^{2^b}, h+h^{2^a}, respectively. Their vanishing forces h=h^{2^a}=h^{2^b}, and the constant coefficient forces h²+h=0. The argument uses only elementary polynomial arithmetic.

**Link to the new binary certificate.** On a field with all nonempty derivative fibers of size four, each pair-output fiber has exactly two centers u,v. If a quadratic certificate u²=A(b)+u B(b) has B constant, that constant c equals u+v for every such fiber. It cannot be zero. Choosing one pair of inputs with centers differing by c produces h with h²+h=c. For every x, the center of x+h is the center of x plus c. The two centers over its same output are exactly this pair, so h is a global derivative period and is not 0 or 1. Hence among canonical monomials with flat four-point derivative fibers a constant linear coefficient is possible only for an exponent of binary weight ≤2. In degree ≥3 the linear coefficient must vary across attained outputs. This is a necessary condition, not itself an exclusion of all higher-weight powers.
