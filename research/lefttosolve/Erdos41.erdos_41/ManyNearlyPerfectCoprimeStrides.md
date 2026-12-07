# Arbitrarily many coprime quadratic strides with almost every site matched in all of them

For every r≥1 and ε>0 there are arbitrarily large ordinary B₃ integer rows of n sites in [0,C_{r,ε} n³], and r pairwise coprime moduli m₁,...,mᵣ, each comparable to n² with constants depending only on r,ε, with the following properties. Every occupied residue fiber for each modulus has at most two points. At least (1−ε)n sites have a partner in every one of the r residue partitions simultaneously. The matched pairs are genuine zero congruences. Moreover, any two distinct one-term sums, or any two distinct unordered two-term sums with repetitions, differ by more than p−1, for a prime p comparable to n. The last separation allows the blocks to be added to an arbitrary finite B₃ prefix at critical scale.

Fix an integer c≥4 and J≥r with r/(2J+1)<ε. Use all sufficiently large primes p. Write c also for its nonzero residue. None of the nonzero powers c^ℓ for 0<|ℓ|≤8J+4r equals ±1 over F_p once the finitely many exceptional primes have been omitted. The allowed sheet exponents are −J≤j≤J, with signs e=±1. Choose a family of parameters u∈F_p^× such that all signed blocks
```
{ ±c^j u^e : |j|≤J, e=±1 }
```
are disjoint for different u, and within each block no coincidence occurs between two distinct displayed symbols. Also exclude u²=±c^ℓ for |ℓ|≤4J+2r. These choices leave Θ_{J,r}(p) representatives: before selecting u omit O(J+r) square roots; every selected u forbids only O(J+r) further candidates of the form ±c^ℓu or ±c^ℓ/u. A greedy maximal selection has the stated size. Use only t=c^j u^e (with no exterior minus sign) as actual field parameters. They are distinct and there are no antipodal pairs among them. Each selected block has 2(2J+1) sites; n is comparable to p.

Use [z]ₚ for the least field representative. Set L=4c^(2J), and for each u define integral lifts
```
E₊=pL+[u]ₚ,       E₋=pL c^(2J+1)+[1/u]ₚ.
X(t)=c^(J+j) E_e,       Y(t)=c^(J−j) E_{−e}.
```
Fix a generator of F_p^×, and use Z(t)=log u in [0,p−2]. In particular X and Y reduce mod p to c^J t and c^J/t. Choose B to be the least even multiple of all nonzero differences c^s−c^l for 1≤l<s≤r (an empty family imposes no condition), above 12(max X+max Y+p+1). All fixed factors and exponent ranges depend only on J,r,c, so B is comparable to p. Define
```
M=B²+B,   N=B²+1,   x(t)=M X(t)+N Y(t)+Z(t),   m_s=c^s M−N  (1≤s≤r).
```
The two coefficients M,N are coprime. A common prime factor of m_s,m_l would divide c^s−c^l, since M is a unit mod that prime. But B, and therefore M, is a multiple of that difference, which makes m_s coprime to it. The m_s are thus pairwise coprime positive integers of quadratic order; all x(t) have cubic order or less.

## Exact triple decoding

A physical triple equality implies equality of each of the three coordinate sums. Indeed the difference is B²(ΔX+ΔY)+BΔX+(ΔY+ΔZ); the chosen bound on B lets one reduce mod B, divide and reduce again to recover all three zeros. In the X coordinate the low part of each term is less than p c^(2J), so equality of the three X's gives equality of the high tags after division by pL. These tags are powers of c with disjoint exponent ranges on the two signs, and distinct exponents for all sheet symbols. Three summands give no base-c carry. Hence the complete multiset of (j,e) sheets is recovered.

The two field reductions recover A=Σt and H=Σ1/t. The equality of log sums and of the sheet multiset gives equality of P=∏t^e, since t^e=c^(ej)u. For equal signs, the product of the three parameters, their sum A, and their reciprocal sum H determine their monic cubic. For two positive parameters a,b and a negative z, P=ab/z and
```
z=(A+P)/(1+PH),     A+P=(a+z)(b+z)/z.
```
The exclusion of antipodal pairs makes this division legitimate. Recover a,b from their sum and product. For the reverse pattern switch every sign and invert P. This proves ordinary B₃ with repeated entries included.

For the promised shorter-sum separation, suppose two sums of the same length one or two differ physically by D with |D|<p. In the above digit identity replace ΔZ by ΔZ−D. The same bounds give ΔX=ΔY=0. Mod p the two parameter sums and reciprocal sums agree. They determine a single parameter directly; for two, the sum A is nonzero by antipodal exclusion and H=A/(t₁t₂), so the product and the unordered parameter pair are determined. Therefore D=0 and the multisets coincide.

## Exact residue fibers

Under t↦c^s/t, the new sheet, when present, is (s−j,−e). The lifts satisfy the exact integer equations X'=c^s Y and c^s Y'=X, and Z is unchanged. The physical difference is therefore divisible by m_s. Conversely if a difference is d m_s, then |d|c^s≤3(max X+max Y+p+1) as c^s≥4 and N<M. Decoding the zero
```
M(ΔX−d c^s)+N(ΔY+d)+ΔZ=0
```
gives ΔZ=0 and ΔX+c^s ΔY=0. Thus the canonical u agrees, and field reduction gives t+c^s/t=t'+c^s/t', forcing t'=t or t'=c^s/t. The guards on u² and on the order of c ensure the latter parameter is present in this block exactly when s−j lies in [−J,J], and it is distinct from t. This proves the two-point bound and the exact matching criterion. A sheet is matched for every s precisely when r−J≤j≤J. The simultaneous fraction is 1−r/(2J+1), as claimed.

This establishes a finite obstruction to ruling out cubic B₃ growth solely from any fixed number of almost-perfect quadratic residue matchings. Its constants may depend on the matching number and tolerance. The exact all-vertex two-modulus theorem with cycles is given separately in *TwoPerfectQuadraticStrideMatchings.md*.
