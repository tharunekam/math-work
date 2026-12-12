# Common-host defects: exact mass-nine classification and joint bound

Continuation of COMMON-HOST-DIVISIBILITY.md at f58a47544678dd1656489f4e8940fd150b9c9f91. All geometry is conditional on W102's regular elementary-abelian ternary translation model for MO 460505 and its weight-21 two-space with a common host. Original geometry and constructive reservations remain with W102 and earlier contributors. This is a support result, not an unrestricted existence theorem.

## Classification by systematic self-orthogonal matrices

Let f be a 3-divisible multiset of projective points over F3 with total mass nine. The possible sorted lists of positive multiplicities are exactly

* (9), (3,6), (3,3,3);
* (1,1,1,2,2,2);
* nine ones.

Proof (finite exact classification). Form a matrix G whose columns are nonzero representatives of the projective points, repeated by multiplicity. Every row-space word has weight divisible by three, hence has vanishing self-dot-product over F3. Polarization implies GG^T=0. The rank r is at most floor(9/2)=4, by nondegeneracy of the ambient dot product. For ranks one and two, the argument in COMMON-HOST-DIVISIBILITY.md (point kernels on the support span) forces multiplicities divisible by three, giving the first three lists.

For ranks three and four, choose r independent columns, permute them to the front, and apply an invertible row transformation to obtain [I_r|A]. All remaining columns must be nonzero. Each of the r rows of A has self-dot-product 2, and distinct rows have dot product zero. Conversely these conditions suffice for self-orthogonality, and hence for 3-divisibility of the projective column multiset. Enumerate the ternary vectors of length 9-r with squared norm 2 (equivalently, weight 2 modulo 3). Enumerate ordered r-tuples of these vectors, retaining only pairwise orthogonal tuples, reject zero columns, then normalize every column by multiplying by its first nonzero coordinate. Count equal normalized columns. This is exhaustive because systematic form loses no projective multiplicity information, and it is a finite computation in ranks at most four. No presumed isomorphism classification is used.

The exact JavaScript implementation mass-nine-defects.mjs enumerates:

| rank | candidate rows | tuples with zero columns | tuples with no zero columns | multiplicity lists |
|---|---:|---:|---:|---|
| 3 | 252 | 146880 | 397440 | (3,3,3):5760; (1,1,1,2,2,2):207360; nine ones:184320 |
| 4 | 72 | 5760 | 46080 | nine ones:46080 |

These are counts of systematic matrices, not inequivalent codes. The three triple-only lists are realized by any repetitions of suitable independent points (ranks 1,2,3). The remaining two lists are realized by the enumerated matrices. In particular every mass-nine multiset either has all multiplicities divisible by three or has maximum multiplicity two. For pure-chart defect f_i=g_i when q=87 (E=0), F_i=9, this gives exactly two possible one-line/two-line pure-chart counts: (x_i,y_i)=(0,9) or (3,3). The first case requires nine distinct deficient charts and the second six. This is a restriction on incidence profiles, not a guarantee of realizability.

## Joint defect mass inequality

Retain the earlier notation e(C), g_s(C), g_t(C), f_i=e+g_i, F_i=sum f_i, E=sum e. The g_i take values in {0,1,2} and have disjoint supports. Assume one total F_s is at most six and the other F_t is nine (interchanging the labels is harmless). If D_s+D_t>0, then

    3E <= 2 F_s.

Indeed f_s is pointwise divisible by three by small-mass rigidity. If f_t is also pointwise divisible by three, their difference g_s-g_t is divisible by three everywhere, hence zero since its absolute value is at most two. Disjoint supports force both g_i=0, contradicting D_s+D_t>0. By the mass-nine classification f_t is therefore everywhere at most two, and so e<=2. Since g_s<=2 and e+g_s is a nonnegative multiple of three at most four, e+g_s is either zero or three. In both cases 3e<=2(e+g_s). Summation gives the inequality. This also covers the case D_s=0: if e were positive it would be at least three, contrary to e<=2.

Consequently if F_s=6 then E<=4, and if F_s=3 then E<=2. In particular the joint totals (6,9) or (9,6) are impossible for q=81,82 and (3,9) or (9,3) impossible for q=84, whenever D_s+D_t>0. The eight excluded previous profiles meet this hypothesis (the earlier formulas give D_s+D_t=F_s+F_t-2E>0). This is an analytic consequence of the finite classification, not an inference from the profile enumeration.

## Exact joint profile regression

For each previous feasible split (x_s,y_s,x_t,y_t), where x and y count one-line and two-line pure charts, test whether the small multiset patterns are compatible. The supports of g_s and g_t are disjoint, with x entries 2 and y entries 1. When one total is greater than nine we conservatively impose only the necessary matching condition on the smaller multiset: enough multiplicities at least 2 for the x double defects and enough positive multiplicities for all x+y defects; for a=9 on the smaller label use exact 2 and 1 because e vanishes there. If both totals are at most nine, enumerate every allocation of the E residual units among the labelled deficient charts and E extra anonymous zero-defect charts. Every allocation on the actual chart set is represented up to permutation of zero-defect charts, since at most E such charts receive a positive unit. Using E extra charts even if too many is a safe relaxation. Check both resulting sorted positive multiplicity lists simultaneously. For a=9 impose e=0 on smaller-label deficient charts. Retain all earlier filters. The result is 285 of 293 candidate quadruples and 5389 of 5590 split profiles, excluding eight quadruples and 201 split profiles. The q=87 count remains fourteen quadruples. These are only necessary conditions.

The enumerator was executed in a JavaScript runtime and the complete result saved in mass-nine-defects-regression.json. A pinned hosted Node replay and arithmetic Lean verification are separate. MassNineDefects.lean only formalizes elementary arithmetic consequences, not the code classification or the geometric incidence argument. Independent owner review remains required. No root solution, constructive reservation change, or upstream filing is claimed.
