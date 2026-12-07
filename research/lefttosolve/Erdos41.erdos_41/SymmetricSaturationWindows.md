# The complete symmetric saturation profile of a finite B_h row

Let the endpoints of a normalized finite row F be 0 and M>0. Count excluded **integer** coordinates on the whole line, including the old sites. For 0≤s≤h−1 let K_h(m,s) be the largest possible number in [−sM,(s+1)M] for an m-site B_h set. Thus s=0 counts the closed hull, and s=h−1 encompasses the entire possible support of exclusion forms.

Form the translation classes in [the closed-hull theorem](SharpHullSaturationPolynomial.md). For each class C, let n(C) be the number of primitive forms in that class. Concretely, fix k,u and a reduced-eligible residue r mod k, and count the representatives in [k+Q(u)−h,h−P(u)]. Then

    K_h(m,s)=1+Σ_C min(n(C),2s+1).

A single B_h row achieves every one of these maxima. For fixed h and s the expression is a polynomial in m, obtained by collecting the contribution according to the support of u. The profile as a function of integer s is increasing and concave.

For a proof put W=2s+1. Representatives in one class are spaced by exactly M in physical value. At most min(n(C),W) of them give distinct values in the open interval of width WM. The integer projection class with k=1 and u=0 contains every integer multiple jM from (1−h)M through hM, and thus has exactly W+1 values in the closed test interval, including both endpoints. Every other class contributes at most min(n(C),W) additional values, since both endpoints are already counted.

Use the same centrally clustered row as in the closed-hull theorem. Write z=Σuᵢaᵢ/M. The admissible closed range of endpoint numerators is [a,b]=[k+Q−h,h−P]. The target open interval is (−sk−z,(s+1)k−z), of width Wk. At aᵢ/M=1/2 their centers coincide. If b−a<Wk, the centered target contains all representatives with positive margin. If b−a>Wk, the target closure lies inside the admissible range, so after a small generic perturbation each eligible residue has W representatives in the target. When the widths agree, perturbation discards one extreme of the closed range and retains all its other integers. The two extremes have the same residue, and its multiplicity is reduced from W+1 to W. The finitely many nonzero choices of u allow one rational perturbation for every s at once. No coincidence of distinct forms occurs on the common integral rescaling. When u=0 and k>1, primitive fractions have no integral endpoint, and the same range comparison holds directly. At k=1,u=0 the two endpoints give precisely the additional one in the formula. Finally each min(n,2s+1) has nonincreasing discrete increments, proving concavity. Outer coverage follows also from the positive mass bound h and negative mass bound h−1 for every normalized primitive form.

For B₃ write d=m−2. Between the core count and the full unrestricted count, the nontrivial intermediate interval is [−M,2M]. Its sharp polynomial in the binomial basis is

    K₃(m,1)=9+32 C(d,1)+63 C(d,2)+69 C(d,3)+40 C(d,4)+10 C(d,5).

For m=2,3,4,5,6,7 the simultaneous triples (core, middle, full) are (5,9,11), (22,41,49), (75,136,154), (207,363,395), (491,831,881), (1040,1699,1771). The differences are masses on the *same extremizing rows*. The theorem states separate and simultaneous cumulative maxima, rather than a maximum for the individual annuli on arbitrary rows.
