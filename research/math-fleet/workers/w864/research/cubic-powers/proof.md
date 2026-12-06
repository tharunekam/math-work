# Cubic supplementary reciprocity for all perfect-cube powers, of either parity

Let s,r be positive integers, 3 not dividing s and 3 dividing r. If k=s^r and 3^(k^4) equals 1 modulo k^4+1, then s is congruent to +1 or -1 modulo 9. This excludes four of the six unit classes for s, including when k is even. The condition concerns the original base s, regardless of how large the 3-part of the exponent r is.

Put t=v2(r), Y=s^(4*2^t), and write r/2^t=3h with h odd. Then Y=1 mod3 and D=Y^2-Y+1 divides Y^(3h)+1=k^4+1. Every rational prime p dividing D is 1 mod3: the norm D is odd and prime to 3; modulo p, -Y is a nontrivial cube root of unity (at -Y=1, D would be 3 modulo p). The required pseudoprime congruence implies that the order of 3 modulo p divides k^4, which is prime to 3; hence 3 is a cube modulo p.

Let omega be a nonreal cube root of unity, and form the Eisenstein integer
pi=omega*(Y+omega)=-1+(Y-1)*omega. It is primary, meaning pi=2 mod3, and has norm D. Its prime-ideal divisors all lie over split rational primes p above, and each local cubic symbol of 3 is trivial. Write (./pi)_3 for the multiplicative cubic Jacobi symbol. The supplementary cubic reciprocity laws for a primary Eisenstein integer a+b*omega of odd norm prime to 3 give
(omega/(a+b*omega))_3=omega^((a+b+1)/3),
((1-omega)/(a+b*omega))_3=omega^(2*(a+1)/3).
These are (1.1)-(1.2) of Z.-H. Sun, On the theory of cubic residues and nonresidues, Acta Arith. 84 (1998), 291-335; see the mathematical formulae on the first page at https://doi.org/10.4064/aa-84-4-291-335 or https://citeseerx.ist.psu.edu/document?doi=6475eade9d48174c4581935f35e9b4a54d0b2302&repid=rep1&type=pdf . As 3=-omega^2*(1-omega)^2 and -1 is a cube, a=-1 now gives
1=(3/pi)_3=omega^(2*(Y-1)/3).
It follows that 9|Y-1. Since the order of s modulo 9 divides 6 and 4*2^t is prime to 3, that order must divide 2, equivalently s=+1 or -1 mod9. For s=1 the conclusion is immediate.

An independent orientation check by direct trial factorization of D and modular exponentiation at each prime tested every Y from 1 to 6000 with Y=1 mod3. Exponents 0,1,2 all occurred. This finite check calibrates the supplementary-law convention; the theorem is unconditional for all indicated s,r.
- check-cubic.js f5d9650efb6cf645ef4a0e1cb6aa071e55b7efc2
- Exact stdout {"allYWithRemainder1Modulo3Through":6000,"exponentCounts":[667,666,667],"checked":2000}
