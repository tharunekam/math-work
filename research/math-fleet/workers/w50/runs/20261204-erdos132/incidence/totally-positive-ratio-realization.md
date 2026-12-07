# Positive quadratic ratios and a single exceptional squared distance

Let K be a real subfield and x a positive real number outside K. If a six-site planar configuration has all its squared distances in K or xK and uses both types, the quadratic and positive-realization results give another positive K-conjugate y of x. Hence the trace s=x+y and norm n=xy lie in K and are strictly positive. In particular no positive power of x is in K: otherwise x and y would be distinct positive real numbers with equal positive integral powers.

Conversely, suppose x outside K satisfies x²−sx+n=0 for s,n in K with s>0 and n>0. Its conjugate y=s−x is also positive. Use the following closed forms.

    a = s/4,       c = n/s,       U = √a,       L = √c,
    V = (s/2−x)/(2U).

The quadratic equation gives V²=a−c. Here U,L>0 and V≠0 since x is outside K. Put P=(0,U), Q=(L,V) and Q′=(−L,V). Every pair of axial sites (kL,0) and (jL,0) has squared distance (k−j)²c in K for k,j in K. The squared distances from (kL,0) to P,Q,Q′ are respectively k²c+a, (k−1)²c+(a−c), and (k+1)²c+(a−c). Also QQ′²=4c. Finally,

    PQ²=PQ′²=c+a+(a−c)−2UV=s/2−(s/2−x)=x.

Adding any natural number of distinct axial sites and retaining Q gives one exceptional unordered pair. Retaining both Q and Q′ gives exactly two exceptional pairs. The two exceptional distances are the same squared length x. The pattern applies for every admissible positive quadratic element, including those whose norm has no square root in K. The construction uses the two-anchor height coordinates also underlying W50's singleton classification.

The witness `TotallyPositiveRealization.construct` provides an injective K-indexed axis with the exact stated distances. The finite sampler `Witness.sample` computes the cardinality of every finite restriction and identifies the entire set of non-ground-field pairs. These source endpoints require a stock kernel check; the precise compiler receipt is recorded separately when available.
