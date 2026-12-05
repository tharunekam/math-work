# Six derivative inputs for x^(2^m+11) for every odd m ≥ 85

On the quadratic tower with w²+w=1 over F₂, parameterize x=A+uw and its conjugate v=A+u(w+1). Over every odd-degree finite ground field these are x and x^q, where q=2^m. For the power x^(q+11), the two split coordinates of its derivative at one are

    L(x,v) = x^11 v + (x+1)^11 (v+1),  L(v,x).

The ground-field line of outputs R+w has split target B=R+w, C=R+w+1. All equations in A,u and R by equality of real and w coordinates are defined over F₂. We establish that the three-fold fibre product over this line has an absolutely irreducible component over F₂ on which the three u coordinates are generically distinct.

## An unramified specialization whose Frobenius order is prime to 23

In split coordinates put H=(X+1)^11+X^11, S=(X+1)^11+B and T=X^11+B. The first target equation gives v=S/H. Eliminating v from the second gives

    E(X)=X(T^11+S^11)+T^11+C H^11.

This polynomial has degree 114 for every R. Setting B=C=0 gives degree 114 by direct expansion. Adding B into either eleventh power changes degree by at most 110 before multiplication by X; the term C H^11 has degree at most 110. Thus its leading term is constant. At R=0, with B=w and C=w+1, direct finite-field division gives a squarefree polynomial with four linear factors, four of degree nine, and two of degree 37 over F₄. The degrees sum to 114. The accompanying split_fibres.py reproduces the calculation by repeated squaring, gcds and distinct-degree factorization. Its finite-field table uses w=2 and w+1=3. A root with H=0 would also have S=T=0 and have multiplicity at least 11 in E, so no root is discarded here. The generic fibre is consequently separable of degree 114 and all sheets specialize without ramification over R=0.

Take the normal closure of the generic ground-field cover of the R-line, including all components if it is disconnected. Base change to F₄ identifies it with the splitting field of E (with F₄ adjoined). Its constant extension over F₄ has degree dividing lcm(1,9,37)=333 because any unramified degree-one place supplies a Frobenius on the generic sheets with exactly the specialized cycle lengths. Equivalently, for the original cover the degree of the constant field divides 666: after adjoining F₄ its degree is divided by gcd(2,c). Thus Frobenius acts on geometric connected components of the generic ordered three-fold fibre product with order prime to 23.

## A smooth point of degree dividing 23

The independent degree-46 certificate in witness.json gives three solutions of this particular line over F_(2^23), of distinct traces 101743, 172934, and 188822. To check the local projection to the R-line is étale at each sheet, put

    L_x(x,v)=x^10 v+(x+1)^10 (v+1),   L_v(x,v)=H(x).

The determinant of the two target equations in x,v is L_x(x,v)L_x(v,x)+H(x)H(v). For the three certified pairs in order it takes the nonzero values 3293035, 2799703 and 198706 in the ground field. The invertible linear change between (A,u) and split coordinates preserves nonsingularity. The product point therefore lies on one geometric component dominating the line. Frobenius to the 23rd power fixes that component; as its orbit length also divides 666, the component is defined over F₂.

## A uniform finite bound

In affine seven-space with variables R,A_i,u_i for three ordered inputs, this component is a curve cut out by six equations of total degree at most eleven. Bézout bounds its degree by δ=11^6 (the same isolated-component bound applies after projective closure). The smooth projective normalization has genus at most (δ−1)(δ−2)/2 by projection to a plane curve. The hyperplane at infinity and the three hyperplanes u_i=u_j each miss the component generically by the displayed smooth affine point. At most 4δ geometric places of the normalization lie above their union, counting intersections with multiplicity. Hasse–Weil gives more than 4δ rational places when 2^(m/2)≥δ², in particular for each odd m≥85. At a remaining rational place all traces are distinct, so x_i and x_i+1 for i=1,2,3 are six distinct inputs with the same derivative. For odd m the exponent is a unit modulo q²−1: gcd(q+11,q−1)=gcd(12,q−1)=1 and gcd(q+11,q+1)=gcd(10,q+1)=1. Even m have gcd(q+11,q²−1) divisible by three. The actual m=23 case and every odd multiple of 23 also follow independently from the direct certificate.

This proof concerns the fixed exponent shape q+11 as m varies and gives a lower bound. It does not determine the exact maximum fibre size.
