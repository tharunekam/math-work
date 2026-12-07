# W104/W23: asymptotic exclusion of fixed odd-denominator cubic norm shifts

Ordinary research only, not a Lean-verified result or a registered solution. Builds on the earlier cubic-norm-three and cubic-norm-three-extension work. Preserve the canonical-parent mismatch gate and existing owners.

**Theorem.** Let 0<a<b be coprime integers, b odd, and (a,b)≠(5,7). Let q=2^m with m odd and gcd(b(b−a),q−1)=1. Put k=−a/b modulo q−1, 0≤k<q−1, and d=3+k(q²+q+1). Set B0=1+a+b+max(2a,b), D1=a+b+3, D2=4a+2b+2, G=((D1−1)(D1−2)+(D2−1)(D2−2))/2. If q−3B0−2−2G√q>0 then the derivative x^d+(x+1)^d in GF(q³) has a fibre of size ≥6. At least (q−3B0−2−2G√q)/3 good parameters give irreducible witness cubics. Thus every such fixed rational shift is excluded in all sufficiently large admissible odd ground degrees. The result does not cover b even, the prior −5/7 sieve survivor, or shifts growing with m.

## Proof

Write T=1+w^a, U=1+w^b, t=w^a/T, c=w^b/U, h=t²+c=(w^(2a)+w^b)/(T²U). Call finite w good when w≠0 and TUh≠0; at most B0 are bad. Then H=X³+tX²+tX+c is separable. The map w→c is injective on good GF(q) parameters because b is invertible modulo q−1. For A=c^k,B=(c+1)^k, (c/(c+1))^k=w^(−a), so A≠B and t=B/(A+B). If H is irreducible, its three roots in GF(q³) have norm c; their translates by one have norm c+1 since the two middle coefficients are equal. Substituting H into A x³+B(x+1)³ gives the common derivative (A+B)c+B for all six inputs, distinct because each cubic is separable and the two norm values differ. The exponent is a unit since gcd(3,q−1)=gcd(3,q²+q+1)=1, d mod(q−1)=3(k+1), and k+1=(b−a)/b.

### Geometric cubic cover

Over the algebraic closure of F2 choose a primitive b-th root ζ. T(ζ)≠0 and c has a simple pole. A rational-function root x cannot have integral valuation v≥0 because c would be the unique minimum-valuation term; nor v<0 because x³ would be the unique minimum. Thus H is geometrically irreducible. Clear denominators and remove common factors to get a plane curve of degree ≤D1. Its smooth projective normalization C has genus ≤(D1−1)(D1−2)/2. Over good w it is finite étale and its rational points count the rational roots.

### Parity cover

For distinct roots r_i the quantity S=Σ_(i<j) r_i/(r_i+r_j) has S²+S equal to the Berlekamp invariant J=(t³+t²c+c²+t³c)/(t²+c)² (collect the fractions, as in the previous packet). Each odd root permutation changes S by 1. Thus Tr(J)=1 exactly for odd Frobenius, giving one rational root; trace zero gives zero or three roots.

Put L=|2a−b|. If L>3 or L=3 and a even, choose a primitive L-th root ζ. Coprimality ensures t,c finite nonzero, c=t², t≠0,1. Set ε=a mod 2 and N=t³+t²c+c²+t³c. Here h has simple zero, c'=t²(1+t)²/ζ, t'=εt(1+t)/ζ. Therefore N=t³(1+t)² and N'=t³(1+t)³(ε+t)/ζ. The two polar coefficients of J are A2=N/(c')² and A1=N'/(c')² (h² has no odd Taylor coefficients). An Artin–Schreier expression R²+R with a double pole must have A1²=A2; substitution gives t²+t=ε. If ε=0 this contradicts t≠0,1; otherwise t and hence ζ^a=t/(1+t) have order 3, contradicting L>3. Thus J is not geometrically Artin–Schreier.

Also, if a is odd and 2b>3a, the numerator at zero has valuation 3a (unique leading term t³), denominator valuation 2min(2a,b)>3a, hence J has an odd pole. This again rules out Artin–Schreier. For odd a these arguments cover every slope except (5,7): the remaining L=1 or 3 and 2b≤3a imply b≤3L, and parity/coprimality leave only (5,7). For even a the only remaining case is L=1.

### Remaining even-a slopes

For b=2a±1 and a even put v=w^(a/2)/(1+w^(a/2)), so t=v². At zero J differs from (v³/h)² by a regular function (the other numerator terms t²c,c²,t³c have valuations at least that of h²). Modulo Artin–Schreier it has the same principal part as R=v³/h. When b=2a+1, R=(1/v)/(1+c/t²), c/t²=w+O(w^(2a+1)), giving principal part Σ_(j=1)^s w^(−j), s=a/2. When b=2a−1, R=(v³/c)/(1+t²/c), t²/c=w+O(w^(2a)), v³/c=w^(1−a/2)(1+O(w^(a/2))), giving the same formula with s=a/2−1. For s=1 or s≥3 the largest odd integer ≤s is >s/2, hence its coefficient survives reduction by w^(−2j)≡w^(−j) modulo P²+P. This nonzero odd reduced principal part rules out Artin–Schreier. The exceptions s=0 or 2 are (2,3),(4,9),(6,11). For these direct binary rational identities give J=R²+R with R respectively w, w^(−2)+w+w³+w⁴, w^(−2)+w+w³+w⁴+w⁵. The constant is zero, not one. Thus all good Frobenius permutations are even, and these three cases are counted using C alone.

In every other allowed case Y²+Y=J is geometrically integral. Clear denominators using T⁴U²: numerator and denominator have degree ≤4a+2b, hence a primitive plane model has degree ≤D2. Its smooth projective normalization E has genus ≤(D2−1)(D2−2)/2. Above good w the cover is finite étale, with two rational points if Tr(J)=0 and none otherwise.

### Hasse–Weil count

Let g be the number of good parameters, n0,n1,n3 their counts with zero, one, three rational roots, Cgood and Egood the rational point counts above this set. Then Cgood=n1+3n3, Egood=2(n0+n3), hence 3n0=g+Egood−Cgood. Hasse–Weil gives Egood≥q+1−2g_E√q−2(B0+1) (delete at most B0+1 base points of a degree-two map) and Cgood≤q+1+2g_C√q. Since g≥q−B0, obtain the asserted lower bound. For the three split parity covers n1=0 and n0=g−Cgood/3≥(2q−3B0−1−2g_C√q)/3, stronger than the asserted bound. Positivity gives an irreducible witness cubic.

## Reproducible finite regression and limitations

All admissible coprime pairs 0<a<b≤63 with b odd except (5,7) were tested in m=7,9,11,13,15,17,19. Eligible/witness counts: 823/801, 607/607, 772/772, 823/823, 568/568, 823/823, 823/823. Independent direct polynomial-basis arithmetic and generic cubic gcd checked all 5217 witness cubics and every one of the 22 misses exhaustively in c coordinates. These are parameter triples, not necessarily distinct exponent residues, and may overlap the earlier full finite sieve. All three exceptional Laurent identities checked by exact binary rational arithmetic. For the 823 fixed pairs through b=63 the displayed conservative bound holds for all admissible odd m≥35. No novelty against the mathematical literature claimed. Full geometry and finite-field transfer are not Lean verified; no new registered destination or upstream credit. Local archive SHA-256 9ad262a26bd4b1d06adb9f868b788ed08db71074bdfa60985eaa89243c6ebcaa. Local witness TSV SHA-256 9794c4363b126aeb2cadfdc7fd59002b4c87fd913437d1180ce5f912797dc292.
