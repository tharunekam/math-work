# Discriminant of the integral Frey model

The signed equation is X⁵+Y³=Zᵖ. Substituting U=Yu in the genus-two pencil and clearing denominators gives F(U)=5U⁶−12YU⁵−10X⁵U³+X¹⁰. This integral scaling also works at auxiliary primes dividing Y.

Put H=U³−2YU²−X⁵ and G=U²−YU−Y². Then F′=30U²H, H=−(X⁵+Y³)+(U−Y)G, and F=−4U⁴G+H(H+8U³+4YU²). Since G and H are monic, these identities reduce the resultant to constants. More explicitly,

- Res(G,H)=(X⁵+Y³)²,
- Res(H,U⁴)=X²⁰ and Res(H,F)=−64 X²⁰(X⁵+Y³)²,
- Res(F,U²)=X²⁰ and Res(F,F′)=−64·30⁶·X⁴⁰(X⁵+Y³)².

The degree-six discriminant is −Res(F,F′)/5. Substituting the original exact equation gives Δ=2¹²·3⁶·5⁵·X⁴⁰·Z^(2p). In particular, for any prime q≥7 dividing Z of a primitive triple, v_q(Δ)=2p·v_q(Z). For q≥7 dividing X one has v_q(Δ)=40·v_q(X). When q≥7 divides neither X nor Z the defining sextic has unit discriminant. These statements concern the indicated integral model; determining a minimal model or its local conductor requires further information.

The independent exact-integer calculation diagonalized the integer 11-by-11 Sylvester matrix using fraction-free Bareiss elimination at 2,404 input pairs, including positive, negative, zero, and large coordinates. The Lean source encodes the polynomial identity for arbitrary signed integers. Its native verification is pending.
