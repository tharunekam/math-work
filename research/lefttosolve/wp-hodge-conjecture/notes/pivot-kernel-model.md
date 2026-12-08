# Explicit finite-coordinate kernel model (staged)

For E = C^d, j a pivot with L(e_j) nonzero, take K = C^{Fin d minus {j}}. Let I insert zero at j, P delete the j coordinate, e=e_j and w=e/L(e). Then P I=id, P w=0, L w=1, and every y decomposes as I(P y)+y_j e.

The correction R=id-w L satisfies L R=0, R e=0 and R y=y on ker L. Set B=R I. These identities give L B=0 and P B=id. If L y=0 then B(P y)=R(I(P y))=R(y-y_j e)=R y=y. Thus B is an explicit continuous linear model of ker L, with exactly d-1 free coordinates. In particular no assumption on a separate model or normed kernel subtype is required in the finite-coordinate analytic parametrization. The second staged theorem substitutes these maps into exists_analytic_level_param. The case d=0 is excluded by the pivot hypothesis itself.

The analytic result is still conditional on a regular zero with a pivot derivative, and supplies analytic germs (not a global algebraic divisor realization). The graph-section singular-jet avoidance supplies such a pivot pointwise once instantiated geometrically: if all coordinate entries vanished, the singular-jet equations would hold at a zero. The global very-ample charts, algebraic smoothness, support realization and period comparisons remain open. No native verdict for the new module or its staged analytic dependencies. Active checker inputs unchanged.

Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474: ContinuousLinearMap/PiProd.lean e2445131faa582f4f15918e90a429b48c053b963; ContinuousLinearMap/Basic.lean 2f0b3d8ffb97e13cba45754da0d12c4693b84a6b. Prior analytic level module 11adab4c595429b1e35de6aa35a72722a77b0069.
