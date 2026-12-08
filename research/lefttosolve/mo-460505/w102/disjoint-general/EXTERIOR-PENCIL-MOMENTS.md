# Congruence-sensitive second moment restrictions for exterior pencils

The unrestricted positive-E theorem and the multiplicity bound at d5838756f6f24e492f0c99435a184701ed4ebf43 give the setting. Retain k,n,s,m,t,r,E and e_L from MULTIPLE-DISJOINT-PLANES.md. Write R=r-m>0, and let a be the least nonnegative residue of t-m modulo h=k-1. The following restrictions are independent of the translation, Bose, and representability hypotheses.

For all a, the exact first moment and pair bound are

    sum e_L = E s,
    sum e_L(e_L-1) <= E(E-1),

where the sums range over all R disjoint lines through the exterior point x. The second inequality counts ordered pairs of distinct disjoint planes through x. Each can be counted on at most one common line.

## Residue lower bounds

Let a_plus=a when a>0, and a_plus=h when a=0. Choose a disjoint plane Q through x, using the positive-E theorem. Every line of Q through x has e_L>=a_plus. Since each other plane of the pencil can share at most one of those s lines,

    E >= 1+s(a_plus-1).

In addition, when a>0 no disjoint line has e_L=0, and

    E s >= a R.

In particular t==1 mod (k-1) implies E>=1+(k-2)s, since m==1 mod (k-1). And unless t==2 mod (k-1), E>=s+1. These bounds are useful even when the uniform lower bound is weaker.

## Sharp lattice second-moment inequality

For every integer b with b==a mod h, every e_L satisfies

    (e_L-b)(e_L-b-h) >= 0,

because e_L-b is an integral multiple of h. Expanding, summing, and using the pair bound gives

    E(E-1) >= (2b+h-1) E s - b(b+h) R.                 (M)

One can maximize the right-hand side over the lattice of b without a search: take

    b = a+h floor((Es-aR)/(hR)).

Then b<=Es/R<b+h. The difference between the right sides for b+h and b is 2h(Es-(b+h)R). Likewise the preceding difference is 2h(Es-bR). These differences establish the claimed maximum (including possible equality at a lattice endpoint). This choice is nonnegative: if a=0 then the mean is nonnegative, and if a>0 then the previous first-moment bound makes the mean at least a. Equality in the expansion requires all e_L to be b or b+h; equality in (M) also requires every ordered pair of disjoint planes through x to share a line.

The inequality uses only exact integer arithmetic. It gives a stronger second moment than the unrestricted Cauchy bound whenever the mean is not on the permitted lattice, and applies to every exterior pencil. It is a necessary condition, not sufficient for existence. It does not assume that the disjoint planes partition the complement or form a parallel class.

## Arithmetic replay

The companion verifier checks the two substitutions and two polynomial expansions used in the preceding uniform bound, the lattice expansion, and the optimizing difference in (M). This is an independent exact-algebra check, not a Lean kernel acceptance.
