# Intersecting two split cubics on the same curve

Let a and b be distinct positive integers with a<b. Take a positive integer t and set c=a+b+ab t. For L(x)=(ax+1)(bx+1), the equality L(x)−(cx+1)=ab x(x−t) makes t a square input. For a nonzero rational H put

    F_H(x) = (x−t)(x+H)^2 − 4H L(x)/(ab).

A positive integral root x of this cubic is a square input. Indeed x≠−H, and (cx+1)/L(x)=(H−x)^2/(H+x)^2. The product L(x)(cx+1) is an integer and the square of a rational, so its square root is an integer.

If u is a positive integer root, J=u²/H gives the same squared ratio at u. Suppose H≠J, both monic cubics split into three positive integral roots, and the roots in each cubic are simple. They share only u, since H/(x+H)^2=J/(x+J)^2 gives (H−J)(x²−HJ)=0. The regular input t is absent from both cubics because F_H(t)=−4H L(t)/(ab)≠0 and similarly for J. These conditions therefore give six distinct positive square inputs.

## Restrictions imposed by both splits

Write h=2H, j=2J. Both are integers since the cubic root sums are t+2H and t+2J. Their product is 4u², with h and j of the same sign. The root product tH²+4H/(ab) gives ab dividing both 8h and 8j. There are unique positive coprime m,n up to exchange, a positive L, and a sign σ with

    2u = Lmn,     h=σ Lm²,     j=σ Ln²,     gcd(h,j)=L.

Choose m<n. Evaluating F_H(u)=0 gives

    u−t = σ · 8(au+1)(bu+1)/(ab L(n+σm)^2).

Consequently, ab divides 8L and L divides 8(au+1)(bu+1). An odd prime divisor of L would divide u and neither factor of the latter product. If 16 divided L then u would be even, both factors odd, and L could not divide their eightfold product. Thus L is 1, 2, 4 or 8.

For even L, both H,J are integers, so the integer cubic root products give the stronger condition ab dividing 4 gcd(H,J)=2L. If L=8, u is even, so ab L dividing 8(au+1)(bu+1) forces the power of two ab to be 1, impossible for distinct coefficients. For L=4 the same argument forces ab≤2. For L=2 it forces ab≤4 from ab dividing 2L.

For L=1, ab divides 8. At least one of h,j is odd. For such an h the integrality of the cubic's first elementary symmetric coefficient of degree two and its root product implies

    h²−4th−(8h/(ab))(a+b) ≡ 0 (mod 4),
    th²+8h/(ab) ≡ 0 (mod 4).

The first congruence forces 8/(ab) odd and a+b odd. Hence ab=8 and (a,b)=(1,8). It also gives h≡1 mod4, forcing the positive sign since h=σ times an odd square. The second gives t≡3 mod4. Thus the only candidate coefficient pairs across all cases are (1,2), (1,4), (1,8). These restrictions apply solely to the two-split regular-section construction.

## Finite calculation

The implementation double_split.cpp deliberately enumerates the broader ab|8L condition for an independent cross-check of the sharper restrictions. For each 1≤u≤5,000,000 it considers both signs and every m<n with gcd(m,n)=1 and Lmn=2u. For each candidate it computes t exactly. The other roots of the first cubic must have sum t+h−u and product (t h²+8h/(ab))/(4u). The analogous formulas for j determine the other two roots of the second cubic. The code checks both discriminants, integral parity, and positivity. It uses GMP for direct verification if both sections split.

The search tested 77,763,041 reduced parameter pairs and 938,742,632 signed coefficient choices. Exactly 32,530 gave a positive integral t. The first, smaller-absolute-parameter cubic split into positive integers twice, for (a,b,c)=(1,2,53) with u=8 or 12; the companion cubic failed both times. No simultaneous positive split occurred at this bound. No explicit limit on the other witness inputs or on t was imposed.

Signed 128-bit temporaries suffice at the explored bound. The larger parameter satisfies |j|≤4u². When n≥2m the denominator L(n−m)²≥|j|/4 gives t≤u+32(u+1)²/|j| even for the negative sign. Thus t j²≤16u⁵+128(u+1)²u². For m<n<2m, |j|<4u and t≤u+8(u+1)². Both bounds and the squared root sums are safely below 2^127 at the stated cutoff. Each estimated square root is corrected by exact integer multiplication.
