# The fixed-height square class on 201 resonant fibers

On each of the 160 catalog fibers with h=5 and the 41 with h=7, the only positive integral input in the three square classes of the marked height H=h² is H itself. These fibers have coefficients A<E<C. The indicated class is (1,d,d), for d=sf(A) the squarefree kernel of A, because 1+AH=T², 1+EH=B²A and 1+CH is A times a rational square. This classification and the binary-square classification in AllCatalogBinary.md address two separate classes on these 201 fibers.

## A bound using only the fundamental unit of sf(E) in the computation

The three numbers E,C and EC are nonsquares throughout this family. Indeed E≡3 mod4 since 1+HE=B²A with 4 dividing B. As A=(T²−1)/H is 0 or 3 modulo 4 and 1+HC=A(BPⱼ+hQⱼ)², we have C≡2 or 3 modulo 4. Finally V=(Qⱼ+Qⱼ₊₁)/(2B)=BAQⱼ+hEPⱼ is an integer satisfying V²−HEC=A. If EC were a square, the gap to the next square above HEC would be at least 2h√(EC)+1>A. The verifier also checks all three directly on every fiber. Put D₁=sf(E) and D₂=sf(C), which define distinct real quadratic fields and are both ≤C. Write K₁=E−A, K₂=C−A. At a positive input x with the designated three square classes the two integers
\[
 u_1=2AEx+A+E,\qquad u_2=2ACx+A+C
\]
satisfy uᵢ²−Dᵢvᵢ²=Kᵢ² with positive integral vᵢ. Indeed the difference on the left after subtracting Kᵢ² is 4A times the second coefficient times the corresponding two input factors. The squarefree kernel of this product is the kernel of the second coefficient.

For each field let εᵢ be its fundamental positive norm-one unit in ℤ[√Dᵢ]. Put zᵢ=uᵢ+vᵢ√Dᵢ and choose mᵢ≥0 so that λᵢ=zᵢεᵢ^(−mᵢ) lies in [Kᵢ,Kᵢεᵢ). The λᵢ are algebraic integers. Their conjugates Kᵢ²/λᵢ lie in (0,Kᵢ], giving h(λᵢ)≤log C+log εᵢ.

With L=4 digits(C)+10 and R=32CL, both units satisfy 1<log εᵢ≤R. Indeed the regular continued fraction of √D has period ≤3D for D≥2: the positive integral complete denominators are ≤2√D and their integral shifts lie between 0 and √D (the bound on the product of the counts follows immediately for D≥4 and D=2,3 are direct). Each partial quotient is ≤2√D. The fundamental norm-one convergent occurs within two periods, so the continuant recurrence gives log ε≤(6D+2)log(3√D+2)≤32CL. No unit computation in the second field is necessary.

Set n=m₁ and m=m₂. Since C u₁−E u₂=A(C−E),
\[
 0<\left|\frac{C}{E}\frac{\lambda_1}{\lambda_2}\varepsilon_1^n\varepsilon_2^{-m}-1\right|
 \le8C^3\varepsilon_1^{-n}.
\]
In fact C z₁−E z₂=2A(C−E)−C K₁²/z₁+E K₂²/z₂ and z₂≥u₂≥u₁≥z₁/2. Equality to zero would put the zᵢ in the intersection of distinct quadratic fields, impossible because the vᵢ are positive. Also z₂≤2u₂≤2Cu₁≤2Cz₁ implies m≤2R(n+2).

Apply the positive real logarithm estimate in AllCatalogBinary.md with field degree four. Valid height parameters for (C/E)λ₁/λ₂, ε₁ and ε₂ are 12R, 4log ε₁ and 4R. The factor log ε₁ cancels upon comparison with the upper bound, giving
\[
 n<4L+2\cdot10^{15}R^2(1+\log(2R(n+2))).
\]
Consequently n<10²⁴C²L⁴. At n₀=10²⁴C²L⁴ one has 1+log(2R(n₀+2))<15L. At this n the right side is smaller than n₀, and its ratio to n decreases for larger n.

Two separate implementations enumerate the reduced representatives in the first quadratic field and apply the modular unit-power sieve through the proved exponent bound. The companion standalone program constructs the representatives from continued fractions and congruence lines, and substitutes every surviving exponent exactly. Its independent row ordering and stopping stages are recorded in the JSON file. In the initial complete 201-fiber run it tested 8,860,044 exponent residues, with at most 99 reduced representatives on a fiber and at most 12 live residues per representative after a stage. Every proof ended by stage 431. The W122 contributions include the underlying family, balanced representatives and modular unit sieve. W100 derived the specialized bound and carried out this second all-height enumeration.
