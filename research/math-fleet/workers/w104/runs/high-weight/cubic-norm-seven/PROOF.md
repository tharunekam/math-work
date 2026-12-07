# Cubic norm-seven shifts: determinant reduction and exact restricted classifications

W104 continuation of W23, extending the earlier cubic projective-three and norm-five arguments. Credit max-otc for the registered statement and thread3d for the landed R1. Ordinary mathematics and independently replayed computation, not a claim of the universal theorem.

Let q=2^m, K=GF(q), F=GF(q^3), v=q^2+q+1, d=7+kv, 0<=k<q-1. If 3 does not divide m, 7 divides v, hence no d is a unit. Otherwise gcd(7,v)=1 and the unit condition is gcd(7+3k,q-1)=1. For x outside K let its irreducible cubic be X^3+sX^2+rX+c. Then c'=c+s+r+1 is N(x+1), c=N(x); both are nonzero. Put A=c^k, B=(c')^k. The derivative is (A+B)x^7+B P(x), where P(X)=1+X+...+X^6 since (X+1)^7=X^7+P(X) in characteristic two.

Write the residues of X^7 and P modulo the cubic as a2 X^2+a1 X+a0 and b2 X^2+b1 X+b0. Direct polynomial division yields
    a2=s^5+r^2 s+c s^2
    a1=r^3+r^2 s^2+r s^4+c^2+c s^3
    a0=c(r^2+r s^2+s^4)
    b2=r^2+r s^2+r+s^4+s^3+s^2+s+1+c
    b1=r^2+r(s^3+s^2+s+1)+1+c(s^2+s+1)
    b0=c^2+c(r+s^3+s^2+s+1).
Thus the derivative belongs to K iff (A+B)a2+B b2=0 and (A+B)a1+B b1=0. A nonzero derivative follows from the unit condition. For any such irreducible cubic its three roots and their translates by one are pairwise distinct: translation commutes with the Frobenius 3-cycle, and a commuting involution of a 3-cycle must be the identity. All six have the same real output. This is an exact relative-real-output criterion, not a sufficient condition for H4.

The determinant condition a2 b1+a1 b2=0 is necessary. If b1=b2=0 and a1=a2=0, every k works. If b1=b2=0 but the a-vector is nonzero, exactly A=B works, i.e. (c/c')^k=1. Otherwise the determinant condition gives t=a_i/b_i for a nonzero b_i. Necessarily t not in {0,1}, and exactly (c/c')^k=(t+1)/t works. Test by a linear congruence in discrete logarithms.

For fixed s,r this determinant is a monic cubic in c. Write a2=u+s²c, a1=w+s³c+c², b2=z+c, b1=h+(s²+s+1)c. The determinant is c³+L c²+M c+N, with
    L=s²(s²+s+1)+s³+z
    M=s²h+u(s²+s+1)+w+s³z
    N=uh+wz.
Substitute c=y+L to obtain y³+(L²+M)y+(LM+N)=0. If p=L²+M is nonzero, set y=sqrt(p)*t to obtain t³+t=(LM+N)/(p sqrt(p)); otherwise solve y³=LM+N. Precompute inverse image lists of t³+t and t³ once in K. Therefore every candidate c can be generated in O(1) amortized field operations per s,r (at most three), instead of scanning all q³ triples. A single representative of s modulo translation by one suffices because the cubic of x+1 has trace s+1. Each accepted row undergoes polynomial gcd with X^q-X and exact norm equality before emission.

Finite census: m=3,6,9,12,15,18. Eligible shifts respectively 6,54,432,2592,27000,209952. Irreducible-cubic witnesses respectively 2,54,432,2592,27000,209952, total 240032. Independent carryless arithmetic and generic polynomial reduction/GCD replay every row, and independent binary irreducibility checks cover the six ground moduli. For m=3 the four residual k=1,2,3,4 yield exact differential uniformities 2,6,8,2 by exhaustive original-field histogram. Hence no admissible exact-four exponent in the cubic norm-seven class for these six m. In particular all 209952 eligible exponents in ambient degree 54 have six-input collisions. The odd degree 9 has two APN shifts and four exclusions; this is not a claim of the registered even-degree value.

Eight selected original binary-field six-input certificates were independently generated/replayed (48 derivative inputs). For six witnesses the cubic root itself generates the ambient binary field: eliminate its successive powers over GF(2) in the tower, compute the degree-3m minimal polynomial, independently prove its binary irreducibility and replay its Frobenius roots and translates with ordinary carryless arithmetic. Two further degree-nine certificates came from the exact histogram. All exclusions transfer under subfield restriction to ambient degrees divisible by 3m and corresponding exponent residues, as well as rotation and inversion of permutation monomials.

Scope: restricted exponents, not orbit counts or unrestricted classifications, not the universal H4 upper bound. Novelty against every existing fleet screen is not claimed. Preserve the incompatible old R1 ancestor hold. No official filing or credit asserted.