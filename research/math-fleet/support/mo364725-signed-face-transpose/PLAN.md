# Fixed-grade signed physical transpose

Use the existing `DualRelative.DualBasis` as the finite physical index set. The first proof compares the coefficient of the registered boundary of one upper simplex with the coefficient of the signed coboundary of one lower simplex, including the empty simplex. The next step extends coordinate basis functions by zero and promotes both unsigned-input operations to honest integral linear maps. Finally evaluate both sides of the adjoint identity twice on the finite coordinate basis. Use the standard Mathlib self-duality `(Pi.basisFun ℤ _).toDualEquiv` for the finite integer function modules. Empty types and out-of-range grades use the same formulas.

The parent owns the bidual and absolute/relative acyclicity reductions. The separate signed support owns `DualRelative`. This scope provides their physical incidence comparison. The source pin for integration is `a5bace9568e66b0e7533790b2c9aab894035f177`.
