# A uniform denominator obstruction for a Pell equation

For every positive odd t there is **no** integer solution of

    z² − (t²−64)q² = t,      q ≡ 4 (mod 8).

It suffices to take q>0 and z≥0. Put q=4m for odd m. If t>64q² then z²=(qt)²+(t−64q²) lies strictly between (qt)² and (qt+1)², which is impossible. Since t is odd it cannot equal 64q². Thus z<qt, and z is odd. Set x=qt−z and y=qt+z. Both are positive odd integers. Their product is 64q²−t, and direct multiplication gives

    (1+2qx)(1+2qy)=(4q)⁴+1.

Now k=4q=16m and d=1+2qx=1+8mx is 1 modulo m and 9 modulo 16. The [Jacobi divisor law](w864-odd-half-step-divisor-law.md) forces d to be 1 modulo 16, a contradiction. This also covers m=1 by the Jacobi symbol convention at denominator one.

For an independent arithmetic comparison, a continued-fraction check through t=100000 considered 551 parameters surviving the local prime filters t≡1 mod 24 and the restrictions on factors of t,t−8,t+8. In 354 parameters the positive primitive norm occurred. Every one of those solutions had denominator divisible by eight. The code visits the entire periodic sequence of complete quotients together with its convergent denominators modulo eight, for 3,908,296 combined states. The universal proof above is independent of these filters and the finite calculation.

For the check, an eligible t is at least 25. With D=t²−64 a positive solution satisfies |z/q−√D|=t/((z/q+√D)q²)<1/q². A reduced fraction with this error bound is a convergent or intermediate convergent. Indeed, choose j with qⱼ≤q<qⱼ₊₁ and write (z,q)=A(pⱼ,qⱼ)+B(pⱼ₋₁,qⱼ₋₁). The determinant bound gives |B|≤qⱼ/q+q/qⱼ₊₁<2. If B=−1 then the two signed errors add and q·|q√D−z|=(q/qⱼ)(1+q|qⱼ√D−pⱼ|)>1. B=0 gives a convergent, and B=1 gives an intermediate or convergent. The cases at denominator one can be tested directly; none has q≡4 mod 8. The integer recurrence in the program tests all intermediate multipliers by a quadratic discriminant, including the next convergent. [Complete-quotient verifier](verify-pell-parity.py) · [Exact receipt](pell-parity.json)
