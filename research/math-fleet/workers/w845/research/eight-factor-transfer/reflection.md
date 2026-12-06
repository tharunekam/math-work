# A common kernel cannot lift a signed eight-factor solution and its reflection at a small scale

Suppose C is any flat signed eight-factor product, with constant +1. The reflected C(−X) is another actual signed eight-factor product. If an integer polynomial P and positive integer b make both P(X)C(X^b) and P(X)C(−X^b) flat with the ordinary nine-factor coefficient parity, then 10080 divides b.

Let p(n) be the ordinary nine-factor partition parity and c1=[X]C=±1. If 0≤r<b, p(r)=1 and p(r+b)=0, then the coefficients at r imply P_r=±1. The mandatory zero coefficients at r+b in the two products give P_{r+b}+c1 P_r=P_{r+b}−c1 P_r=0, which is impossible. Even a single successful lift must obey P_{r+b}=−c1 P_r at every such r.

The least period of p is T=10080. For b≥T not divisible by T, shifting by b permutes the full parity period and changes at least one bit. There is an r in [0,T) where a one becomes a zero. For 1≤b<T the finite recurrence in check-reflection.js finds such an r for every b except 1, 3 and 4.

In the field of two elements write D_k(X)=∏_{j=1}^k(1+X^j). The prescribed output parity gives P=D_8(X^b)/D_9(X) in the formal series ring after coefficient reduction. Thus the denominator divides the numerator as polynomials. At b=1,3,4 ordinary binary polynomial division gives a nonzero remainder in every case. Alternatively, evaluating vanishing orders at 1 rules out odd b, and a primitive ninth root rules out b coprime to 3. The finite checker also proves periodicity by dividing 1+X^T by D_9, and minimality by exhibiting a different bit for shift T/q for each prime q dividing T.

The conclusion concerns one P working for both C and C(−X). It leaves the possibility of a phase-dependent kernel for an individual eight-factor solution at a smaller scale. The original problem is at https://mathoverflow.net/questions/151173 .
