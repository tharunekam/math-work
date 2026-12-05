# Restricted digits of interval B3 sets

Let A be a B3 subset of [1,N], with three summands and repetitions allowed, and let f(N) be the corresponding extremal cardinality. Fix positive integral radices q_0,...,q_{k-1}. In the least-significant-first expansion

    a = Q n + sum_j (q_0 ... q_{j-1}) r_j,       Q = product_j q_j,

restrict each r_j to a fixed nonempty digit set R_j contained in {0,...,q_j-1}. The resulting subset is X. Set d_j=|R_j| and T=floor(N/Q). For k=0 the digit products below equal one.

## Exact re-encoding into the original extremal function

Suppose each R_j injects by addresses c_j into a cyclic B3 set modulo u_j; take its integer representatives between 0 and u_j-1. Replace the digit r_j with the address c_j(r_j), the input radix q_j with u_j, and keep the high quotient n. The encoded integer lies between 0 and U(T+1)-1, where U=product_j u_j. The map is injective by ordinary mixed-radix uniqueness.

An equality between two triples of encoded sums modulo u_0 gives the same multiset of zeroth digits on both sides. Thus their *integer* address sums are equal. Subtract the common address sum and divide the original equality by u_0. Repeating this argument gives equal digit multisets at each position separately and equal sums of the high quotient. Therefore the sums of the original integers agree. Their triples coincide because X is B3. Moving the encoded interval by one yields the finite bound

    |X| <= f(U(T+1)).

The orderings witnessing equality in different digit positions need not agree; only the sum in each position needs to be recovered. Individual product addresses are not being used as a Cartesian-product B3 code. The same argument works for any summand count h with cyclic Bh address codes. W34DigitBoxes.selected_card_le_maxCard is the Lean candidate for this statement, using the same maxCard as the original interval problem.

## A second bound by entropy

For a positive integer d define

    B(d) = (d^3/6) 2^(3/d) (3/4)^(1/d^2).

For every choice of input digit sets, independently of any cyclic codes,

    |X|^3 <= 6(3T+1) product_j B(d_j).                          (1)

The empty X case is immediate. Otherwise choose three independent uniform labels in X. The entropy of their ordered triple equals 3 log|X|. Their integer sum determines their label multiset, so at most six ordered triples have any given sum. Therefore its entropy is at least 3 log|X|-log6. This integer sum is a function of the sum of their high quotients and the unordered triple of digits at each position. The high sum has at most 3T+1 values; entropy subadditivity applies regardless of dependence between the different digit positions.

At a given position the three independent digits have a common law p on at most d labels. Let M be their unordered multiset. Summing the ordered probabilities according to the numbers of orderings (6, 3, 1) gives

    H(M) = -log6 + sum_i f(p_i),
    f(x) = -3x log x + 3(log2)x^2 + log(3/4)x^3,     f(0)=0.

For 0<x<=1, f''(x)=-3/x+6log2+6log(3/4)x is increasing since its derivative is 3/x^2+6log(3/4)>0. Its maximum f''(1)=-3+6log(3/2)<0. Jensen now shows H(M)<=-log6+d f(1/d)=log B(d). Adding the bounds over positions proves (1). The entropy of the ordinary arithmetic digit sum, if smaller, may replace H(M) for a specified digit alphabet and distribution.

This use of independent label samples is the entropy bound familiar for the binary multiple-access adder channel and binary Bh codes. Gabrys et al., *Reconstruction of Sets of Strings from Prefix/Suffix Compositions*, IEEE Transactions on Communications 71 (2023), discuss the binomial coordinate-entropy bound in the section on binary Bh codes. Primary paper: https://par.nsf.gov/servlets/purl/10573116 . Here the stated bound permits unequal digit alphabets, arbitrary mixed radices and a tail interval. The binary exponent alone is not claimed as a new coding bound.

For two allowed labels at every position, B(2)=8/3^(3/4). Cubing the finite bound for a base-five interval with k digits and bounded high quotient gives O((8/3^(3/4))^k) for |X|^3. This is smaller than 4^k from merely counting the four possible digit multisets, even though the unrestricted digit box itself has 2^k points. The finitary estimates concern restricted digital profiles; they do not give a new upper bound on unrestricted f(N).

For a dense interval sequence |A|^3/N -> lambda>0 and fixed q_j, suppose the digit-box mass converges to p. The two estimates yield

    lambda Q p^3 <= min(Lambda U, 18 product_j B(d_j)),

where Lambda=limsup f(N)^3/N and the first term uses the chosen cyclic codes. Both distributional bounds are unconditional. Neither requires independence of the digit positions of one label.

## Digit restrictions on limiting minor phases

The same entropy calculation also restricts the phase laws of B3 arrays. Let N_j tend to infinity, |A_j|^3/N_j tend to lambda>0 and N_j ||k theta_j|| tend to infinity for every fixed nonzero integer k. Let nu be a weak limit of the empirical laws of a theta_j modulo one. The ordered positive-three sum bound of six and equidistribution on its container [3,3N_j] give lambda nu*nu*nu <= 18 Haar. The signed bound from the mixed-window note gives lambda nu*nu*tilde(nu) <= 6 Haar. Equidistribution here only uses a geometric sum for each fixed Fourier mode, and positive continuous tests pass to the limit. The same statements hold after translating nu; both convolution measures are then translated.

Take the usual high-to-low mixed-radix subdivision of the circle into Q=product q_j equal half-open cells, and restrict its first k digits to selected alphabets. If the box has positive mass p under nu, let eta be the conditional probability. Its threefold positive convolution has density at most 18/(lambda p^3) on the circle, by positivity of measures. The entropy of its Q-cell quantization is at least log(lambda p^3 Q /18), since no cell probability exceeds 18/(lambda p^3 Q). For a point x use its representative in [0,1), and write Qx=floor(Qx)+s with 0<=s<1. The quantized bin of x+y+z modulo one is determined by the unordered digit triples and floor(s_x+s_y+s_z), which takes at most three values. The proof of (1) now gives

    lambda Q p^3 <= 54 product_j B(d_j).

If each chosen digit alphabet has at most two symbols, use the signed sum instead. On a two-point alphabet, the digit's signed sum is an affine copy of the integer count Z=Y_1+Y_2-Y_3 for three independent Bernoulli(s) digits. A singleton contributes zero entropy. On the four possible values {-1,0,1,2}, the total outer probability is s(1-s)<=1/4. Splitting by the outer-versus-inner event bounds H(Z) by log2 plus binary entropy at 1/4, equal to log B(2). The signed fractional tail floor(s_x+s_y-s_z) takes at most three values. Hence

    lambda Q p^3 <= 18 B(2)^b,

where b is the number of genuine two-symbol positions. In particular nu gives zero mass to every translate of any fixed base-four Cantor digit set with at most two permitted symbols per digit: its length-k prefix box has Q=4^k and B(2)<4, so the bound tends to zero. A finite or countable union of such translates has zero mass as well. This conclusion concerns minor-phase support, including digit sets of dimension one-half that a single arc exponent one-third does not exclude.
