# Uniform correction of approximate mixed four-sum deformations

Fix one critically growing infinite B₃ row and a prescribed positive-frequency mixed four-slot system as in RainbowHigherSumRigidity.md. Write E for all of its genuine mixed equalities, and Δ_e f for the signed sum of the vertex values in equation e. There exists a constant C depending on this row and coloring such that, for **any Banach target** X and any vertex map f with ε=sup_e ‖Δ_e f‖<∞, one can find an exact deformation P f with
```
sup_a ‖f(a)−(P f)(a)‖ ≤ C ε.
```
The map P can be chosen linear and to fix all exact deformations. The same C works for every Banach space X. The statement applies to the critical B_h systems above as well. The bound is modulo all exact deformations, which can include finite offsets in addition to physical slope.

## Completion and bounded inverse

Let V be the real universal vertex space, and choose finitely many actual sites F whose classes form a basis. Such a choice exists by the rational rank theorem. For a real-valued map f on the sites define
```
‖f‖_* = max_(v∈F)|f(v)| + sup_(e∈E)|Δ_e f|.
```
On the space Y of maps with bounded defect this is a norm. Moreover every coordinate evaluation f↦f(a) is bounded for it. Indeed the basis identity expressing the class of a in terms of F lifts to a finite real linear combination of actual equation rows. Its finitely many coefficients bound |f(a)| with a constant allowed to depend on a. Hence a Cauchy sequence in this norm converges at every site. Its anchor values and equation defects converge uniformly, so the pointwise limit belongs to Y and convergence holds in the norm. This proves completeness.

The map (λ,g)↦[a↦λa+g(a)] from ℝ⊕ℓ∞(A) to Y is bounded and bijective: surjectivity is the bounded-defect rigidity theorem, and injectivity follows from unboundedness of the physical sites. By the bounded inverse theorem,
```
|λ|+‖g‖∞ ≤ C ‖f‖_*.
```
Let I f be the unique exact real deformation agreeing with f on F (extend basis values linearly on V). For f−I f the anchor term in the norm is zero. If λ is its unique slope, P f=I f+λa is exact and the requested inequality follows. Both interpolation and the slope limit are linear; exact inputs are fixed.

For a Banach-valued f one uses the identical finite real coordinates for the interpolation I f and obtains an exactly additive vertex map with values in X. By BoundedDefectRainbowEscape.md the normalized map f−I f has a unique vector slope v, equal to the norm limit of (f(a)−I f(a))/a. For any norm-one scalar functional ℓ, the preceding scalar estimate applies to ℓ(f−I f) with its slope ℓ(v), and with defect at most ε. Duality of the norm now gives the same C for f−I f−av, as claimed.

## Cost of a finite derivation

Let W be the span, within finitely supported real functions on the vertices, of the actual signed equation rows r_e. Define p(w) as the infimum of Σ|c_e| over finite representations w=Σ c_e r_e. For four slots one has ‖w‖₁≤8p(w), so p is a norm. In the other direction,
```
p(w) ≤ C ‖w‖₁   for every w∈W.
```
To prove it, Hahn–Banach duality on (W,p) expresses p(w) as the supremum of |L(w)| over functionals with |L(r_e)|≤1 for every e. Extend each such linear L algebraically to all finitely supported vertex vectors; its values on the unit vectors give a vertex function f with |Δ_e f|≤1. Since w annihilates exact deformations, |L(w)|=|⟨w,f−P f⟩|≤C‖w‖₁. This proves the estimate. Consequently for every η>0 an exact finite derivation exists with coefficient mass ≤C‖w‖₁+η. For rational w one can choose rational coefficients to arbitrarily small extra cost by rational Gaussian elimination on the resulting finite linear system.

The argument bounds coefficient mass. It does not give an effective value of C, an upper bound on the furthest vertex in a certificate, or an upper bound on the number of equations used.
