# Sharp asymptotic for failure of universal progression separation

Put φ=(1+√5)/2, S={F_s+F_t²:s,t≥2, 3∤s or 3∤t}. For fixed k≥2 let B_k(Y) count the positive d≤Y for which two of the full residual sets (n+jd)−S, 0≤j<k, intersect at some base. Equivalently some pair of full *prime* witness sets intersects at some positive base: if a positive multiple hd=v−u with u,v∈S and h<k, take n=3+u and use the same admissible odd prime 3 at positions 0 and h. Conversely, any shared prime gives that difference.

For h≥1 take a simultaneous period P_h of F_s mod h and of s mod 3. Let
ρ_h(r)=P_h⁻² · #{(s,t) mod P_h : (3∤s or 3∤t) and F_s+F_t²≡r mod h}.
These are unconditional frequencies, summing to 8/9 for each h. Define
C_k=(1/8)∑_{1≤h<k}∑_{r mod h}ρ_h(r)².
Then, as Y→∞ with k fixed,
    
    B_k(Y)=C_k (log_φ Y)^4 + O_k((log(2Y))³).

In particular the *actual full positive difference set* satisfies |(S−S)∩[1,Y]|=(8/81)(log_φ Y)^4+O((log(2Y))³). The finite joint periods make every C_k a positive explicit rational number. This sharpens the earlier fourth-power upper bound to a main term with a power-saving in the logarithm.

## Relation to earlier W47 results

The finite rectangle reduction and the every-base fourth-power upper bound were already proved in `shift-difference/NearDifference.lean`, `SparseDistances.lean`, and `SparseGoodStep.lean`. The single-gap constant 8/81 follows from the earlier full signed difference theorem, commit `4e50dcd354897a2fdda0794e03af95ac56531884`. The earlier step-spectrum computation also covers lengths through 154,368, including 1,024. The additional analytic result here is the **different-multiplier leading coefficient for the union of bad steps for each k**, with the cubic error, together with the fixed-step positive-density nonempty matching argument in the companion notes. The 1024-input, 29,646-prime complete pack is a new concrete application. The earlier spectrum is being rechecked with explicit true-prime counterwitnesses at each smaller step. The arguments below give a direct proof of the generalized asymptotic.

## Reduction to bounded index quadruples

Write L=log_φ Y. For each multiplier h<k take g=hd>0. Apply the already established unrestricted joint index reduction to its two shift rows with B=(k−1)Y (or the integer part) and K the least integer ≥6 with B<F_(K−3). Aside from the two axis cases, every such representation has s,u≤2K and t,v≤K with K=O_k(L). Axis gaps are O_k(L²) distinct positive g and hence contribute only O_k(L²) possible d. Thus every other bad step is witnessed in a common box of O_k(L) indices on each of four axes. The reduction only needs to give one bounded representation; any additional axis representations do not alter the estimate.

Order the four *exponents* of the terms in the signed difference, namely s,2t,u,2v. For a large fixed H depending only on k, call a quadruple separated when its smallest exponent is at least H and any two of its exponents differ by at least H. In the box above, nonseparated quadruples number O_(k,H)(L³): one exponent is bounded or two exponents differ by one of finitely many constants. This includes the repeated-coordinate and zero-difference degeneracies. Their union over the finitely many h contributes O_k(L³) exceptions as distinct steps.

## Unique decoding of signed separated quadruples, also across multipliers

The two term types F_i and F_j² have positive leading magnitudes c φ^e, with (c,e)=(1/√5,i) or (1/5,2j). By Binet their relative errors tend uniformly to zero as e→∞, for the squared type as well as the ordinary type. In a separated signed sum scaled by 1/h, the other terms combined have magnitude at most O_k(φ^(−H)) times its leading term. The scaled signed sum is thus in a narrow relative interval about ±cφ^e/h, with its sign agreeing with the leading sign. The same bound applies to each nonempty remaining subsum after deleting one or more of its largest terms.

Over the finite choices of c and h, distinct scaled centers cφ^e/h have a uniform positive *relative* separation. To see this, possible ratios are (c/c′)(h′/h)φ^a for integral a; ratios in [1/2,2] involve only finitely many a. Equality of two centers of the same type forces φ^a=h/h′ rational. By conjugation or the Fibonacci formula, that forces a=0 and h=h′. An equality between different types would make √5 φ^a rational (possibly after inversion and negating a). Its conjugate would then imply φ^a+((1−√5)/2)^a=0. This Lucas number is nonzero for every integer a, since the two absolute values differ for a≠0, and their sum is 2 at a=0. Thus cross-type coincidences never occur.

Choose H so the relative intervals are disjoint, with both Binet and accumulated lower-term errors included. A positive value d represented by a separated quadruple identifies the unique multiplier h, the type and index of its largest term, and its sign. Subtract the *exact* term divided by h, then repeat on the remaining signed subsum. No nonempty separated subsum is zero, by dominance. The four labels occur precisely once each (ordinary positive, squared positive, ordinary negative, squared negative), hence the recovered terms uniquely identify the original ordered quadruple. In particular no two separated quadruples, even at different h, contribute the same positive integer d. Collisions with nonseparated quadruples have no effect on this injective count and produce at most the already bounded error in the upper estimate.

## Counting the separated contributions

For a separated quadruple with |F_s+F_t²−F_u−F_v²|≤hY, dominance bounds its largest term by O_k(Y). All ordinary indices are therefore at most L+O_k(1), and squared indices at most L/2+O_k(1). Conversely take the box s,u≤L−A, t,v≤L/2−A, with A a sufficiently large fixed constant (and integer floors everywhere). Each term is then ≤Y/4 once Y is large, so every positive difference is at most Y and in particular at most hY. These upper and lower boxes differ by O_k(L³) quadruples. Enforcing eligibility and congruence only decreases the discrepancy. Removing nonseparated quadruples costs the same order.

For fixed h the number of eligible pairs (s,t) in either index box with shift residue r mod h is (ρ_h(r)/2)L²+O_h(L), by periodicity and rectangle boundary estimates. Two shifts have difference divisible by h exactly when their residues agree. Summing the squares of these counts produces (L⁴/4)∑_r ρ_h(r)²+O_h(L³) ordered pairs. After removing nonseparated tuples, interchange of the positive and negative shift rows pairs the two signs, and zero is impossible. Dividing by two and summing over h, using uniqueness across all multipliers, proves the formula. For h=1 the only residue has frequency 8/9 and the displayed coefficient is 8/81.

The asymptotic concerns uniform separation over the base and does not prove that every input has a prime representation. Its finite arithmetic progressions and the true 1024-input matching are tested separately.
