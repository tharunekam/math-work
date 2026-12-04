# From actual closed points to arithmetic mass

The verified MassEstimates packet controls every degree >= 2 by the summable square-norm majorant and shows that a common summable error leaves the normalized prime sum unchanged. NumberFieldClosedPointMass now proves the actual maximal-spectrum residue sum has limit 1 and that deleting finitely many coefficient primes does not change it. IntegerOpenSpreading independently proves that finitely generated integer models in the generic localization lift injectively into one actual integer principal open.

The next exact connection is the closed-point degree census. Over a finite field k with q elements, residue fields of a finite-type k-algebra A have cardinal q^n, with n their positive module degree. Degree-one closed points biject the actual k-valued algebra maps. For every finite extension K/k of degree n, closed points of degree n inject into A-valued K-points by choosing residue embeddings and recovering their kernels.

For a fiber of relative dimension d, a uniform bound #A(K)<=M*#K^d bounds the n-th degree contribution at exponent d+1+t by M*q^(-n*(1+t)). The entire degree >=2 contribution is therefore at most 2*M*q^(-2). A degree-one count q^d with square-root relative error C*q^(-1/2) contributes q^(-(1+t)) with error at most C*q^(-3/2). Their sum is precisely the majorant required by MassEstimates.arithmetic_mass_order_one_of_error.

Remaining work is to establish these bounds uniformly for the actual fibers after one integer localization, reindex the actual maximal ideals by coefficient prime and residue degree, and add the component contributions. These are proof obligations, not assumptions of the submitted target. MO-361229 is still IN_PROGRESS.
