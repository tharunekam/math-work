# Mixed-core two-sided bisector energy (ordinary proof, research only)

Extends FIBER-ENERGY.md and the previous MIXED-CORES.md. No root solution or unrestricted planar bound. We use distinct odd split primes for the nonrectangle factors.

Let A,B be disjoint integral masks with n,m points, respectively, in a common radius-R disk. Each selected prime is classified by one of the earlier exact local core alternatives: common isotropic line, A-center star (A at its center, B on its two isotropic arms), B-center star (reverse), or opposite rectangle diagonals with nonisotropic tag differences and nonzero isotropic mixed differences. Let L,S_A,S_B,T denote the corresponding products, S=S_A S_B, P=L S T. Rectangular prime powers also work, but we keep nonrectangle primes squarefree. Put
    C_A = sqrt(L) S_A sqrt(S_B),  C_B = sqrt(L) S_B sqrt(S_A).
For A-pins and unordered B-pairs, let M(b,c) count equal-distance pins, and Q(b,c) be the product of rectangle moduli at which b,c have equal tags. Write E_A=sum M and W_A=sum M log Q.

**Claim.** If 2R<C_A, every pair has M<=1, hence K>=m/(1+(m-1)/n). Otherwise put D_A=log(C_A T/(2R)) and H_A=max(0,log(C_A sqrt(T)/(2R))). When D_A>0,
    E_A D_A <= (nm/4+binom(m,2)) log T + binom(m,2) H_A,
    K >= m / (1+(1/2+(m-1)/n) log(T)/D_A + ((m-1)/n) H_A/D_A).
The B-pin analogue interchanges n,m and S_A,S_B. If 2R>=C_A then H_A<=log(T)/2. In the balanced case, whenever D_A>0 and 2R>=C_A, K>=n/(1+2 log(T)/D_A). If T=1 the positive-margin case is entirely the first case (2R<C_A).

In particular, for balanced masks, a fixed-power margin
    log(sqrt(L) S^(3/4) T / (2R)) >= delta log(P), delta>0
implies K>=n/(1+2/delta) (or K>=n/2 in the first case). This strictly improves the earlier mixed-core squared-radius power threshold L*S^(5/4)*T^(3/2) to L*S^(3/2)*T^2, up to the fixed-margin formulation. When local incidence is approximate, apply the earlier cap-free extraction and trim the two cores to s>=n(1-3 sum sqrt(eps_p)); their actual K is no larger than the original. Use the same bounds with s. Fixed n:m proportion has K>=c(delta,H)n under the corresponding margin, not a little-o certificate.

## Proof
For any B-pair with M>0, h=c-b=g*u, g>0 integer gcd and u primitive. The actual bisector identity is 2(a-b) dot u=g*N(u). Any two pins differ by an integer multiple of v=(-u_y,u_x).
- A-center prime p: all A-pins have a common residue, hence p divides their bisector parameter differences by primitivity.
- B-center prime p: h=0 mod p. If N(u)=0 mod p, it contributes p to N(u); otherwise p divides g and the bisector identity forces (a-b) dot u=0 mod p. Since N(a-b)=0 mod p and the perpendicular line of a nonisotropic vector is nonisotropic, a=b mod p. All pins then have a common residue and p divides the parameter differences.
- Common-line prime p: h has zero norm mod p. If h is nonzero mod p, g is a unit, so N(u)=0 mod p. If h=0 and N(u) is nonzero mod p, the preceding argument again makes all pins equal to b mod p. Thus each such p gives either a primitive norm factor p or a parameter factor p. This works even when A/B share local line residues.
- Rectangle modulus q dividing Q: as proved in FIBER-ENERGY.md, both N(u) and every pin parameter difference are divisible by q.

Let I be the product of line and B-center primes contributing primitive norm factors, J the product of the others in those groups; IJ=L S_B. Take d=S_A J Q. All pin parameter differences are multiples of d, and I Q | N(u). Consequently their normalized integer parameters s (parameter/d) have physical unit step at least
    d sqrt(N(u)) >= S_A J Q sqrt(I Q) >= C_A Q^(3/2).
For every remaining rectangle modulus q in T/Q, the map s mod q to pin residue is injective because d is a unit and u primitive. Hence there are at most two residue values. If M>=2, distinct s have span <=2R/(C_A Q^(3/2)). Multiplying nonzero differences and using the two-class pair count exactly as before,
    log(2R/C_A) >= log Q+(log T)/2-log(T/Q)/(2(M-1)).
It follows that
    M log Q <= M(log(2R/C_A)-(log T)/2)+log T+H_A.
For M=1 this holds by Q<=T and the definition of H_A; M=0 is trivial. If 2R<C_A the spacing bound already forbids M>=2, proving the first case by Cauchy-Schwarz. Otherwise sum the inequality over the m choose 2 pairs. At each pin and actual fiber the rectangle tags partition it in at most two parts, so W_A>=(E_A/2-nm/4)log T. Subtract to obtain the stated budget. Cauchy-Schwarz yields nm^2/K<=nm+2E_A. The two-sided result follows since max(C_A,C_B)>=sqrt(L) S^(3/4). All inequalities concern actual collisions and actual complete distance palette, with arbitrary sparse masks and nonuniform quotas.

## Edge review
Nonisotropic perpendicular assertion follows from dot/determinant identities over F_p and invertibility of the norm of u; zero vectors are allowed. The center-star case does not assume primitive mixed residues. Only rectangle q use nonzero mixed residue and opposite-diagonal nonisotropy. No conclusion is drawn for D_A<=0. The lower bound is not an upper-envelope count. The result does not say an arbitrary planar family satisfies local core hypotheses. This proof and the earlier energy proof are ordinary mathematical arguments; the existing Lean aggregate only formalizes elementary algebraic interfaces. A second independent reviewer has not reviewed them.
