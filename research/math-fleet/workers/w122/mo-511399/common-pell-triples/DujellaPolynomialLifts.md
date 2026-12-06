# The moving input 666 and all polynomial lifts from the first and third coefficients

Keep the notation in TwistedEightHeights.md. Write S=pⱼ+pⱼ₊₁, so the third coefficient is C=S²−8. Dujella's published five-input triple (1,8,28440881) is the h=1,j=4 fiber, where p₄=781, p₅=4552 and S=5333. Its four family inputs are 1,609960,20720703,3555109. The fifth, 666, is given by a function that varies with both parameters.

Put X=(S−5)/8. The identity (S²−8)(S−5)+8=(S+3)(S−4)² implies

$$(1+X)(1+CX)=[(S+3)(S−4)/8]^2.$$

Thus for positive integral X the cubic is square precisely when 1+h(S−5) is square. At the published example this is 73². The earlier PronicFamilySpectrum.md recovers Dujella's point by a separate finite translated-square search.

The case j=2 never gives this extra input, for every positive h. Its last radicand is 64h⁴+80h³+16h²−8h+1, strictly between the squares of 8h²+5h−1 and 8h²+5h. At j=−1, S=3 gives a negative input. For all other j retaining the regular mark, h divides the nonzero integer (j−2)(j+1). Consequently for any fixed finite index range there are only finitely many h to test, without imposing a parameter height bound.

## Classification in the rational polynomial ring

Every X∈Q[S] for which (1+X)(1+CX) is a square in Q(S) is obtained by the following nine unit orbits, allowing repetitions and both signs of the ordinate. Write Y²=(1+X)(1+CX), H=2CX+C+1 and V=2Y. Then H²−CV²=(C−1)². Since the polynomial ring is integrally closed, Y is a polynomial. Set z=S+√C. The coordinate ring is Q[z,z⁻¹], with S=(z+8/z)/2 and conjugation taking z to 8/z.

For i,k∈{0,1,2}, put e≡i+k modulo two with e∈{0,1}, and define

$$E_{ik}(z)=(z-2)^i(z-4)^{2-i}(z+2)^k(z+4)^{2-k}.$$

Every α=H+√C V is of the form

$$\alpha=(z²/8)^m\, z^e E_{ik}(z)/c_{ik},\qquad m\in\mathbb Z,$$

where cᵢₖ=16(−1)ⁱ(√2)⁴⁻ⁱ⁻ᵏ(√8)ᵉ is rational and nonzero. Indeed (C−1)²=(S−3)²(S+3)², and the two conjugate pairs of primes above its roots are 2,4 and −2,−4 in the z coordinate. Unique factorization forces the indicated exponent distributions and leaves an arbitrary unit, a rational multiple of a power of z. At z=√8 the defining expression for H gives α=1. The same must hold at z=−√8. The evaluation Eᵢₖ(√8)=16(−1)ⁱ(√2)⁴⁻ⁱ⁻ᵏ proves the parity constraint and the stated normalization. Conversely the displayed expression and its conjugate yield polynomials H,V. Their norm is (C−1)² by its divisor and value at ±√8. Since H=1 at both roots of C, X=(H−C−1)/(2C) is a polynomial and Y=V/2 gives the required square identity.

At any odd positive integer S≥5 all words producing a positive integer X can be found in a finite range. The two local roots of C in Q₂ exist since C≡1 modulo eight; the two values of z have 2-adic valuations one and two, because their product is eight and their sum is 2S. Thus the two valuations of z²/8 are −1 and 1. Both valuations of the word with m=0 are at least −7 because cᵢₖ has valuation at most seven. Their sum is 2v₂(C−1). If the specialized X is integral, the rational Y with integral square is integral, so both conjugates H±√C V are 2-adic integers. Necessarily |m|≤2v₂(C−1)+7.

## Natural binary orbit

For a fixed Pell height h, every positive integer x with 1+x=Kp² and 1+8hx=q² for integer p,q belongs to the bilateral Xⱼ sequence. In q²−4h(h+1)p²=1−8h, multiplication by N+√(N²−1) preserves integrality. Reduce the positive embedding of q+p√(N²−1) into the interval from √(8h−1)/√(N+√(N²−1)) to √(8h−1)√(N+√(N²−1)). Since the norm is negative, (N²−1)p²≤(8h−1)(N+1)/2. Therefore Kp²<2K. This forces |p|=1 and |q|=2h−1. Signs and the unit action recover the entire asserted orbit. If K is squarefree this covers its full individual first-factor square class; the integer-p condition is retained in general.

These proofs concern a specific polynomial lifting mechanism and a specific binary orbit. A sixth mark on another part of the cubic remains possible.
