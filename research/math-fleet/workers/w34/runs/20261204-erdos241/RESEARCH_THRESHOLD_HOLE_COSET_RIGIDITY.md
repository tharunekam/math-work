# Rigidity at the square-root signed-hole threshold

Let finite abelian G contain a B3 set A of m labels, and put H=G outside A+A-A, h=|H|. Suppose along a sequence m tends to infinity and h/sqrt(m) tends to 1/sqrt(2). Then for all sufficiently large indices H equals a coset of a subgroup of G.

The proof below gives the equality condition for the Galois-weighted norm bound. Excluding the exact-coset case is a separate argument of the companion signed-hole analysis. Taken together the two results rule out a sequence approaching this threshold. They concern holes in a finite group.

## The two weights

Use the counting Fourier convention F=sum_A chi and W=sum_H chi. Let w be the average of |W|^2 over the Galois orbit of chi (equivalently over units modulo the group exponent), and write E for the uniform character average. Both E w and E |W|^2 equal h. Vanishing of W, and hence positivity of w, is constant on an orbit. By the exact signed identity at nonprincipal chi,

```
F (|F|^2-c) + F(2chi) conjugate(F) = -2W,     c=2m-2,
```

so F is nonzero throughout every orbit of positive w. For each such orbit the product of F over distinct conjugate character positions has absolute value at least one: it is a positive integer in absolute value, equal to a power of an algebraic-integer norm. In particular the average of log |F| on that orbit is nonnegative.

For either v=w or v=|W|^2, the mixed orthogonality count gives

```
m h <= E[v |F|^2] <= m h + h(h-1).
```

For the averaged weight, first fix the unit u in W(u chi). Distinct hole labels x,y require a difference equal to u(x-y) in A, which has at most one ordered representation by B2. The diagonal x=y gives mh. Average in u after this count. The unaveraged weight is the case u=1.

Let L be the ordinary low class, with chi and 2chi nonprincipal and Q=|F|^2<=m. Let U be the ordinary high class Q>m with the same principal restrictions. Uniformly on the nonprincipal characters |F|=O(sqrt m), by the identity and the initial bound |F(2chi)|<=m. On ordinary characters |F(2chi)|=O(sqrt m). On U the identity gives Q=2m+O(sqrt m). On L it first gives |F|=O(h/m) by c-Q-|F(2chi)|>=m-O(sqrt m), then more precisely

```
|F| <= (1+O(m^-1/2)) |W| / m.
```

Both weights satisfy 0<=v<=h^2. Characters of order at most two occupy at most 1/m of the dual since the doubles of the m labels in A are distinct. Their v/h mass is O(h/m). The principal term in E[v Q]/(mh) contributes h m/|G|=O(h/m^2) using 2(|G|-h)=m^3-m^2+2m. Consequently for either v,

```
E[1_L v]/h = 1/2+O(m^-1/2),     E[1_U v]/h = 1/2+O(m^-1/2).
```

These fractions use h asymptotic to sqrt(m/2). On a uniform ordinary orbit of positive w the low fraction is at most 1/2+o(1) uniformly over those orbits. Indeed log|F|<=log((1+o(1))h/m) on its low part and log|F|<=log((1+o(1))sqrt(2m)) on its high part, while its uniform logarithmic mean is nonnegative.

It follows that every orbit-invariant test 0<=v<=w obeys

```
E[1_L v] = (1/2) E[v] + o(h).                                 (1)
```

The upper bound follows from the orbitwise low-fraction inequality. Apply that bound also to w-v and subtract it from E[1_L w]=h/2+o(h) for the reverse direction. Order-two and principal orbits have total w-mass o(h).

## Near equality forces near-maximal additive energy of the holes

Let u=w/h^2 and z=|W|^2/h^2; both range from zero to one. In the global norm calculation use the sharper low bound with |W| itself in place of h. Positive-w low modes have W nonzero. Divide by h and retain their negative log penalty:

```
0 <= E[w log|F|]/h
   <= (1/2) log(sqrt(2m)) + (1/2) log(h/m)
      + E[1_L w log(|W|/h)]/h + o(1).
```

Zero weights are omitted from all log sums. The error in replacing the two masses by 1/2 is O(log(m)/sqrt(m)). The exceptional nonprincipal and the principal terms also have vanishing normalized logarithmic upper contribution. The two leading logs sum to o(1) at the threshold in the statement. It follows that E[1_L w(1-z)]=o(h), using 1-z<=-log z. In particular E[1_L w z]=h/2+o(h). From the unaveraged mass E[1_L |W|^2]=h/2+o(h) we get E[1_L |W|^2(1-u)]=o(h). The elementary inequality

```
u(1-u) <= u(1-z) + z(1-u),      0<=u,z<=1,
```

now gives E[1_L w(1-u)]=o(h). Apply (1) to the orbit-invariant v=w(1-u). This yields E[w^2]=(1-o(1))h^3. Jensen on each orbit gives E|W|^4>=E[w^2]; also E|W|^4<=h^3 by |W|<=h and Parseval. Therefore

```
E|W|^4 = (1-o(1))h^3.                                          (2)
```

## High energy gives a coset up to o(h) points

Let r(d)=|H intersect (H+d)|. Then sum r=h^2 and sum r^2=E|W|^4. Put eta=1-E|W|^4/h^3 and choose tau tending to zero with eta/tau tending to zero (e.g. sqrt(eta)+h^-1/2). For P={d:r(d)>=(1-tau)h}, Markov applied to sum r(d)(h-r(d)) gives sum_{d outside P} r(d)<=eta h^2/tau. Hence |P|=(1+o(1))h. For x,y in P the translation triangle inequality for symmetric difference yields r(x-y)>=(1-2tau)h, so |P-P|<=h/(1-2tau). Eventually |P-P|<(3/2)|P|.

Here T=P-P is a subgroup: for each d in T, the two translates P-x and P-y (d=x-y) inside T intersect in more than |P|/2 points. Thus |P intersect (P+d)|>|P|/2; for d,e in T this and |P intersect (P-e)|>|P|/2 give d+e in T. T already contains zero and is symmetric. We have |T|=(1+o(1))h. Since 0 belongs to P, it lies in T together with P. Then sum_{d in T}r(d)>=(1-o(1))h^2. This equals the sum of squares of the populations of the T-cosets. A coset H0 therefore has at least (1-o(1))h holes, and its symmetric difference with H has size d=o(h).

## Eliminating all remaining discrepancies

Suppose on a subsequence that d>0. Let D=1_H-1_H0, a signed integer mask with sum |D|=sum |D|^2=d. Denote its Fourier transform by V, and put w_D=orbital average of |V|^2; E w_D=d. Every orbit with w_D>0 has W nonzero. Outside T annihilator, the transform of the coset vanishes and V=W. Inside T annihilator the coset transform has modulus |T|, whereas |V|<=d<|T|, so W is nonzero there as well.

The same mixed orthogonality argument, now with signed cross terms, gives

```
|E[w_D Q] - m d| <= d(d-1).
```

Consequently the w_D/d fraction in each of U,L is 1/2+O(m^-1/2). This uses d<=h and w_D<=d^2, including the order-two and principal estimates above. The w_D/d mass of the annihilator of T is at most d/|T|=o(1). On L outside that annihilator we have |W|<=d; everywhere |W|<=h. The orbital lower bound and the previous logarithmic calculation with w_D/d in place of w/h now give

```
0 <= E[w_D log|F|]/d
   <= (1/2) log(sqrt(2m) h/m) + o(1)
      + (w_D/d mass of L outside T annihilator) log(d/h).
```

The coefficient of log(d/h) tends to 1/2; the logarithm tends to minus infinity. This contradiction proves the claimed eventual exact coset identity.

All Fourier and energy manipulations in this note are a written argument. The input B3 signed-fiber identity is verified separately in W34GroupSigned. No interval asymptotic is asserted.
