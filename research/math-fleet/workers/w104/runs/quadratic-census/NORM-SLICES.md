# Finding six-input certificates for norm powers over quadratic fields

Write K=GF(q) with q=2^m. Choose η∈K of absolute trace one. In L=K[ω], where ω²+ω+η=0, write x=A+Bω. Relative Frobenius is conjugation, sending ω to ω+1. Set N=x x^q=A²+AB+ηB². For f(x)=x·N^i with i>0, the derivative at input difference 1 is

    Df(x) = x(N^i+(N+B+1)^i)+(N+B+1)^i.

Fix t in K*, prescribing the coefficient of ω in Df(x). For B outside {0,1} let Z=N/(B+1). The necessary and sufficient condition on Z for its imaginary output component is

    (Z+1)^i+Z^i = t / (B(B+1)^i).

Use a table of these single-variable derivatives in K. Each pair {Z,Z+1} corresponds to the translation {x,x+1}. From its chosen representative recover x by solving the Artin–Schreier equation

    (A/B)² + A/B = Z(B+1)/B² + η.

If it has a root, the two values of A differ by B. The first real output component is R=A(t/B)+(N+B+1)^i. Replacing A by A+B adds t to R. Choose the member giving a canonical representative of the real-output pair {R,R+t}. Three distinct recovered input pairs at this same real output and t certify six equal derivatives. Using one representative from each {Z,Z+1} avoids double counting. The program independently re-evaluates the recovered pairs in the original full field.

Initialization for one exponent is O(q) finite-field evaluations and memory. A scan at prescribed t loops over B∉{0,1} and the exact matching entries in the single-variable lookup table, with at most two quadratic reconstructions per entry. Its running time is O(q + the number of matched entries), with early exit upon finding a collision. The table and polynomial identity apply at every half-degree. They make no claim that a given t, or this family in all degrees, always yields a six-point obstruction.

A torus slope congruent to a signed power of two modulo q+1 is reduced to f(x)=x·N^i by a Frobenius rotation of its exponent. The function and its rotation have identical fiber sizes. The verified witnesses are given in the coordinates of the original exponent.
