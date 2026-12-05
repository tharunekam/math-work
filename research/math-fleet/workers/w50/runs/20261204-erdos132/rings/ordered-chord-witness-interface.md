# Ordered chord values and the finite witness interface

This note describes the research modules that connect regular-polygon coordinates to the serialized collision witnesses for Erdős 132. In the formulas n is the order of the outer polygon, m divides n, and p is the parity of the aligned relative phase. The two allowed values of p are 0 and 1. The same p is used to enumerate physical cross distances and to read the witness table.

## Ordered rows

For residue k, the cross angle is (2k+p)π/n. At radii R and S its squared chord length is R²+S²−2RS cos((2k+p)π/n). Reflection across the real axis preserves the cosine. The representative angular index is min(k,n−k−p), where the natural-number subtraction is taken after adding k+p. When p=k=0 the unused alternative n is outside the residue range.

The representatives are consecutive from 0 through the largest index satisfying 2j+p ≤ n. Their number is (n+2−p)/2 with integer division. Positive radii make these chord values strictly increasing, since cosine is strictly decreasing on [0,π]. In one polygon, deleting the identity direction leaves the indices i+1 for 0 ≤ i < n/2. Thus the cross list has either the same length as the internal list or one extra entry. The two list-to-finset theorems identify their elements with all squared distances in the angular model.

Each cross row represents one oriented residue if p=j=0 or 2j+p=n. Every other row represents two. The nonzero internal row i represents one oriented residue when 2(i+1)=n, and two otherwise. The finite counts concern angular sectors. Multiplication by the number of physical pairs in each sector and division by two for internal ordered pairs belong to the physical multiplicity modules.

## Evaluation at a common root

Let ζ = exp(πI/n). It has exact order 2n. For 0 ≤ e ≤ 2n, the integer polynomial Xᵉ+X²ⁿ⁻ᵉ evaluates at ζ to 2 cos(eπ/n). The folded exponent is e=2j+p for the upper-semicircle index j. The cross squared chord is therefore R²+S²−RS(ζᵉ+ζ²ⁿ⁻ᵉ). Setting S=1 gives the monic polynomial T²−C·T+1 in the radius ratio. A unit internal row gives 2−C. For an m-gon dividing n, multiply its local folded exponent by n/m before evaluating at ζ. This makes all entries of one witness share the same primitive root.

For a stored fixed-order s and an internal row k, the actual constructor uses exponent 2k(n/s). Its fixed sector has the squared value for radii 1 and 1. Its variable sector uses radii r and r. The cross-sector constructor uses exponent 2j+p and radii r and 1. These equalities hold directly for the `PolygonResiduePairs.Sector.magnitude` function, including both orientations of the cross radii.

## First-collision interface

At one parity, an overlap of the numerical cross spectrum with the internal spectrum of either circle supplies an actual sorted cross index j and internal index i. If the fixed circle has radius S, divide squared distances by S² and take r=R/S. If the fixed circle has radius R, divide by R² and take r=S/R. Once the table supplies a witness with fixedOrder=s, crossIndex=j and internalIndex=i, the real squared equality is equivalent to the complex equation required by `certified_rows`,

```
r^2 − (firstCos n p w).value ζ * r + (firstConstant n w).value ζ = 0.
```

Positive unequal original radii imply that r differs from 0, 1 and −1. The finite witness check and its weight budget are independent subsequent steps.

| Module | Principal result |
| --- | --- |
| RegularChordAngles | Strict semicircle order and residue reflection |
| RegularChordOrder, RegularChordCounts | Explicit sorted lists, complete spectra and cardinalities |
| RegularChordRealParts, ChordPhaseCoverage, RegularChordPhases | Exact real-part sets from the root coset enumeration |
| RegularChordFibers, RegularChordWeights | Identification and cardinalities of squared-value sector fibers |
| RegularCyclotomicCosine, RegularChordPolynomial | Primitive root, integral coefficient and homogeneous squared evaluation |
| RegularChordExpression, RegularSectorValues | Exact witness expressions and actual sector constructors |
| RegularFirstCollision, RegularOverlapCollision | The matching monic equation, both radius choices and same-parity row selection |

The arithmetic fiber count is supplied by `RegularFoldWeights`. The root-group parametrization is supplied by `RegularRootParameters` and `RegularRootCovers`. The physically normalized finite sets are supplied by `PhysicalChordSpectra`. The serialized data use `PolygonPolynomial` and `PolygonResiduePairs`.

The separate exact modular-angle replay in `check_aligned_root_residues.py` covers every divisor order and every exceptional phase for 2 ≤ n ≤ 160. It agrees with the proposed row indices for 16,359,310 projected directions. Native Lean acceptance is recorded separately, module by module, in the verifier receipts.
