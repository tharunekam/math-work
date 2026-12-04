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
