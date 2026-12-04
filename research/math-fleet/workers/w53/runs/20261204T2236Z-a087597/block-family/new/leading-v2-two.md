# A degree-independent obstruction for a strict decimal plateau

Suppose the input is triangular with index P(10^k)/3, with integral polynomial P. Assume the strict plateau correspondence of the Math04 inverse-output construction. In its notation write R for the centered input numerator, d for its degree, S for the integral triangular output index, and s for its degree, with 0<s<d and 2s<2d. For each 0<i<2d the signed and unsigned difference groups are

    E_i = -[X^i] R²/8,       B_i = 5[X^i](S²+S).

They vanish together. Each E_i consists of the same decimal digits as B_i with a sign attached to each digit. The constant coefficient r_0 of R is odd. These are the hypotheses required below.

**Theorem.** No such identity has v₂([X^d]R)=2. This excludes every input degree and all magnitudes of the other coefficients. In the normalization |[X^d]R| in {2,4,8} times 10^J, the excluded leading magnitudes are 4 and 20.

**Digit fact.** If a signed integer word E corresponds to the unsigned word B and 5 divides B, then their 2-adic valuations truncated at three agree. Indeed the lowest nonzero digit occurs in the same position in both. The units digits agree up to sign modulo ten, so E and B have the same parity and 5 divides E. If both are even, each is a multiple of ten. Delete the units zero; the signed and unsigned integer values of the remaining words agree up to sign modulo twenty. Choose the sign of the new units digit, since changing any higher sign changes the value by a multiple of twenty. Thus E/10 and B/10 are equal up to sign modulo four, distinguishing odd, twice odd, and zero modulo four. Multiplication by ten proves the assertion. It includes the zero pair by assigning it valuation infinity.

**Proof.** By the integrality of E_i, every nonconstant coefficient r_i of R is a multiple of four. To see this inductively, the coefficient of X^i in R² equals 2r_0 r_i plus sums of products of smaller positive-index coefficients, divisible by sixteen. Since r_0 is odd and 8 divides that coefficient for each 1≤i≤d, the claim follows. Write

    R = r_0 + 4U,         S = s_0 + V,

where U and V have zero constant term. The assumption makes the leading coefficient of U odd. For every 0<i<2d,

    -E_i = [X^i](r_0 U + 2U²),
     B_i = 5[X^i]((2s_0+1)V + V²).

Let W be the polynomial with coefficients 0 or 1 lifting V modulo two. By the digit fact, reduction coefficientwise modulo two gives U = W+W² in F₂[X]. This equality covers degree 2d too, since both sides have degree below 2d. In particular, W is nonconstant and has degree t=d/2, since the left side has degree d modulo two. Write U modulo two as X^(2t)+G, where G has zero constant term and degree less than 2t. Evaluation at one gives G(1)=1 in F₂.

Put V=W+2C for an integer polynomial C. For i>2t, B_i is divisible by four: the linear term has degree less than 2t, W² has degree 2t, and V²-W²=4(WC+C²). At degrees 2t<i<4t, all E_i are likewise multiples of four, so [X^i]U² is even. Modulo two U² contains one term at 2j for each odd coefficient of U at j. Therefore G has degree at most t. It follows from W+W²=X^(2t)+G that W=X^t+Z with deg Z≤t/2, since any higher term of Z² would exceed deg Z and t. In F₂,

    G = X^t + Z+Z².

Lift G to a zero-one coefficient polynomial when forming integer squares. Since U ≡ X^(2t)+G modulo two its square is congruent to (X^(2t)+G)² modulo four. In the range 2t<i<4t the only contributions to that square are the coefficients of 2X^(2t)G, since G² has degree at most 2t. Thus at these degrees (-E_i)/4 modulo two equals [X^i](X^(2t)G). By the digit fact, B_i/4 has that same parity. Since V=W+2C and W² has degree 2t, we obtain the following identity over F₂, where the subscript means retain only degrees strictly greater than 2t:

    (W C + C²)_{>2t} = X^(2t)G.

There are no terms on the left at or above 4t because deg C < 2t. From now on C denotes its reduction modulo two. The right side is nonzero since G(1)=1. Consequently n=deg C is greater than t; the highest term on the left then comes uniquely from C², so 2n=2t+deg G≤3t. It follows that deg(ZC)≤2t. Write the portion of C above t as X^t H. The portion of degree at most t contributes nothing above 2t to X^t C+C². Dividing the displayed identity by X^(2t) yields

    H+H² = G.

At one the left side vanishes while G(1)=1. This contradiction proves the theorem.

The proof uses exact polynomial correspondence and decimal-group congruences. It gives no assertion about the unrestricted infinitude question. Its characteristic-two argument places no bounds on the coefficients or their signs.

## Two further valuation phases

Continue with U=(R−r_0)/4, V=S−s_0. Suppose the leading coefficient of U is even. Let W be the zero-one polynomial representing V modulo two, L the zero-one representative of U modulo two, and V=W+2C.

If W is nonzero, write t for its degree. Since L=W+W² modulo two, its degree is 2t<d. For i≥d the coefficients B_i are multiples of four, as s<d, W² has degree strictly below d and V²−W²=4(WC+C²). At i>d the same holds for E_i. If 4t>d, the term at i=4t in 2U² has valuation one, giving a contradiction since 4t<2d. Thus 4t≤d. At degree d, reduction modulo four now gives

    0 = r_0 U_d + 2 [X^d] L² (mod 4).

The L² coefficient is odd exactly if d=4t. If W vanishes, L vanishes too and the displayed relation instead gives 4|U_d.

If v₂(r_d)=3, then U_d is exactly twice an odd integer. The preceding argument forces W nonzero and d=4t. In particular the input degree must be divisible by four and the largest output index with an odd coefficient is exactly d/4. For i>d the coefficient E_i is divisible by eight since U²≡L² modulo four and deg L²=d. Hence B_i is divisible by eight, and the portion of WC+C² in degrees above d vanishes modulo two. If the reduction of C had degree n>d/2, its square would give a term of degree 2n>d which could not cancel against WC. Consequently every coefficient of V above d/2 is divisible by four.

If v₂(r_d)=4, then 4|U_d and 8 does not divide U_d. We have either W=0 or 4t<d by the degree-d relation. Therefore U²≡L² modulo four has no nonzero coefficients of degree at least d. This time E_d is four modulo eight, and E_i vanishes modulo eight in all higher groups. The digit fact again transfers these assertions to B_i. Since W² has degree below d, the polynomial WC+C² over F₂ has highest term in degree d. Its reduction C must have degree n strictly greater than t if W is nonzero; otherwise both terms have degree <d. Thus the top term comes from C², and d=2n. When W vanishes, the same conclusion follows directly from C². In particular d must be even, and the largest output index whose coefficient is two modulo four is d/2.

In particular an odd-degree strict plateau could only have v₂(r_d)≥5, including all genuine odd degrees at least seven. The normalization admits |r_d|=8,40,200 in valuation three, and 80,400,2000 in valuation four. A valuation-one leading coefficient was already impossible from 4|r_d.

## A first restriction in valuation five

Suppose d is odd, v₂(r_d)=5, v₅(r_d)≥2, and the second-highest input exponent u satisfies 2u<d. The strict plateau gives 2s=d+u. In this case there is still no identity.

The degree comparison above gives deg W<d/4 if W is nonzero. Since U_d is divisible by eight, all E_i for i≥d and below 2d vanish modulo eight: L² has degree strictly below d and the only possible linear contribution is at d. Thus all B_i at those degrees vanish modulo eight. Write V=W+2C_1+4C_2 using zero-one coefficients for C_1 and integral coefficients for C_2. The portion above or at d of WC_1+C_1² then vanishes modulo two. Its highest term would be C_1² if deg C_1≥d/2, as deg W<d/4, so deg C_1<d/2. Also deg C_2≤s<3d/4 by 2u<d. At degree d the expansion

    V² ≡ W² + 4(WC_1+C_1²) + 8WC_2 (mod 16)

has zero coefficient on the right, by the three degree bounds. As s<d, 16 divides B_d. But E_d=-r_0 U_d because 2u<d. Hence E_d has 2-adic valuation three and is divisible by 25. In fact E_d and B_d both have two trailing decimal zeroes: E_d is divisible by 100, and the first nonzero decimal position is shared. Delete these zeroes. The reduced signed and unsigned words agree up to sign modulo four, so their original values have the same 2-adic valuation if either has valuation three. This contradicts 16|B_d. The argument includes the cases W=0 or C_1=0 by skipping degree comparisons involving the zero polynomial.

The normalized magnitudes in valuation five are 800, 4000 and 20000, each satisfying the 5-adic hypothesis. This also excludes the degree-seven input with second-highest exponent three at those leading magnitudes, for arbitrary coefficients.

## The full degree restriction in valuation five

For any odd d with v₂(r_d)=5 and 25|r_d, a necessary condition is

    s ≥ 7d/8, or equivalently u ≥ 3d/4.

In particular **no degree-seven strict plateau** has v₂(r_d)=5, since s≤6. This strengthens the preceding restriction without assuming 2u<d.

First all nonconstant coefficients of U are divisible by five. Indeed 5|E_i for all the groups, and 5|r_d, so R² modulo five is constant. Its root R in the polynomial ring over F₅ must likewise be constant. Consequently 25 divides E_i throughout d≤i<2d: all coefficients of U² are divisible by 25, and the only possible linear contribution is r_0 U_d, a multiple of 25. In this range E_i is already zero modulo eight by the preceding proof, so the signed and unsigned words share at least two terminal zeroes. After deleting two zeroes, the words agree up to sign modulo four. Therefore E_i/8 and B_i/8 have the same parity throughout this range.

Use zero-one binary-layer polynomials W,C,L,A and integral remainders H,J such that

    V = W+2C+4H,          U = L+2A+4J.

Work over F₂ in the identities that follow. As above L=W+W². If W is nonzero, write t=deg W; the earlier argument gives 4t<d and deg L=2t. We already know deg C<d/2, including the case W=0. At each index i>2t (at every positive i if W=0), divide the even group values by two and compare modulo two. Since W² has degree at most 2t and V²−W² is divisible by four, this gives

    A_i + [X^i]L² = C_i.

This applies also above d, where the three relevant coefficients are zero. In particular deg A ≤ max(4t, deg C) whenever W is nonzero. If 4t>d/2 then the leading term of L² cannot cancel against C and deg A=4t.

At degrees i≥d, the expansion of 2U² modulo sixteen contributes 8(LA+A²), since the degree of L² is less than d. At d alone, r_0 U supplies the additional term eight modulo sixteen. In the expansion of V² modulo sixteen only 8WH can contribute at i≥d, because W², WC and C² all have degree less than d. Comparing the parities of the groups divided by eight gives, in F₂[X],

    (LA+A²)_{≥d} + X^d = (WH)_{≥d}.

Neither polynomial has terms at or above 2d. If W=0 then L=0, and the odd coefficient at d on the left contradicts the vanishing right side. Hence t exists and is positive. If 8t≥d, the inequality is strict since d is odd. Then deg A=4t and deg(LA+A²)=8t. The displayed relation implies s+t≥8t, since deg H≤s. In particular 7t≤s<d. If 8t<d then already 7t<d. Therefore always t<d/7, and the bound on deg A yields deg(LA)<d. Since d is odd, A² contributes nothing at d. The left side thus has coefficient one at d, forcing s+t≥d. When 8t<d this implies s≥d−t>7t as well. In both cases s≥7t and s≥d−t. It follows that d≤s+t≤8s/7 as claimed.

These exclusions rely on the decimal sign correspondence at every degree, without any bounds on terminal roots or interior coefficients. The normalized degree-seven input may still have leading valuation six, seven, eight or nine.

## A septic restriction in valuation six

Suppose d=7, v₂(r_7)≥6, and 125|r_7. The strict shape has u≤5, s≤6. First the high-degree binary identity from the preceding proof now reads

    (LA+A²)_{≥7} = (WH)_{≥7},

since r_0 U_7 is zero modulo sixteen. Its proof only needed 25|r_7 and a 2-adic valuation of at least five up to that last comparison. If W were nonzero then deg W=1, deg L=2, deg C≤3 and deg A=4 by the earlier layer computations. The left side would have degree eight and the right side degree at most seven. Hence W=L=0. Thus U and V are even polynomials and their halves have the same reduction A modulo two, of degree at most three; the agreement follows from the even-group comparison modulo four at all positive degrees.

We next show that E_i,B_i are divisible by 125 throughout i≥7 below degree fourteen. All U_i are divisible by five as before. Now every E_i,B_i is even and divisible by five, so a common decimal zero can be deleted. Consequently the conditions 25|E_i and 25|B_i are equivalent at every i. If 5|r_0, all E_i are multiples of 25, forcing (2s_0+1)V+V² to be zero modulo five. Thus V is the zero polynomial modulo five: a nonconstant polynomial cannot cancel its own square in its top degree, and V has zero constant. The high B_i are then all multiples of 125.

If 5 does not divide r_0, the polynomials U/5 and (2s_0+1)V+V² have the same nonzero coefficient positions modulo five. There is no top truncation issue, since 2U_7² is divisible by 25. If V modulo five has positive degree h, then U/5 modulo five has degree 2h≤5, since U_7 is divisible by 125 and u≤5. Thus h≤2. If h=2, the coefficient of degree eight in U² has 5-adic valuation exactly two, hence E_8 does also. Since 8|E_8 and its decimal signed and unsigned words have identical trailing-zero counts and units digits up to sign after removal, B_8 must have 5-adic valuation two. Write V=V_0+5V_1, lifting V modulo five to a polynomial V_0 of degree two. In the coefficient of X^8, V_0² vanishes. For B_8/25 to be nonzero modulo five requires [X^8](2V_0V_1) nonzero modulo five. If s≤5 this is impossible. If s=6, it requires v₅(V_6)=1. But E_12=-4U_7 U_5 is divisible by 10^4: U_7 contributes at least four powers of two and three of five, and U_5 is divisible by five. So B_12=5V_6² has four terminal zeroes or more and 25|V_6, another contradiction.

We now have h≤1, or V=0 modulo five. In either case 25|U_i for i>2. At degrees i≥7, every product contributing to U² has a factor of index >2; both factors are divisible by five, so the product is divisible by 125. The linear term can occur only at degree seven, where 125|U_7. This proves the high E_i are multiples of 125 in this second case. In both cases one of each pair has been shown divisible by 125, and the high groups are divisible by eight. They therefore share at least three decimal terminal zeroes, giving 125|E_i,B_i in either case.

Finally write U=2A+4J and V=2A+4H with integer polynomials J,H, lifting A with zero-one coefficients. Since deg A≤3, at degrees seven and above 2U² vanishes modulo 32, while V² modulo 32 equals 16(AH+H²). If v₂(r_7)=6 then r_0 U_7 has valuation four. After deleting the three common decimal trailing zeroes, signed and unsigned words agree up to sign modulo four. Thus E_i/16 and B_i/16 have the same parity whenever i≥7. This gives

    (AH+H²)_{≥7} = X^7  in F₂[X].

If deg(H modulo two)≤3, the left side is zero. Otherwise its leading term comes uniquely from H² and has even degree. This contradiction excludes valuation six for every normalized degree-seven plateau, for any interior or terminal coefficients. The surviving normalized valuations are seven, eight and nine. At these larger valuations the same argument forces deg(H modulo two)≤3.
