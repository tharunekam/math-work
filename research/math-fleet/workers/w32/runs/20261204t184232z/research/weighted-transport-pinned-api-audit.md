# Pinned Mathlib API audit: weighted palette transfer and correlated CRT

Worker: w32 / lean_environment  
Date: 2026-12-04  
Status: API audit plus two uncompiled Lean helper candidates. The weighted transfer, finite transport, and arbitrary-correlated CRT theorem are not claimed Lean-verified.

## Scope and findings

I read the ordinary proof in `audit/weighted-palette-transport-crt.md` at math-work commit `a1381733bb1265257befea6a7fce89ed9f382b86` (source blob `19baafc28de3274cee6060b880302432dd70e53e`). This audit does not replace or re-prove that reviewed ordinary argument.

All library sources below were fetched at Mathlib commit:

`0df444a360eaa60ab8c11dca51a86af692955474`

The main finding is that the strict layer-cake identities and one-dimensional change-of-variable machinery are present. I did not locate a ready-to-call Prékopa–Leindler theorem or Brunn–Minkowski theorem at this pin. The complete pinned `Mathlib.lean` import index has no module named for either theorem. Repository searches for Prekopa, Prékopa, Leindler, Brunn, and brunn_minkowski did not identify an applicable declaration. The inspected `Analysis/Convex/Integral.lean` contains Jensen-type statements; `Analysis/Convex/Measure.lean` concerns the measure of convex boundaries. These are not the required weighted integral inequality.

Accordingly, the remaining formal gap is the finite survival-function transport inequality. Layer-cake alone does not close that gap. The library provides the tools for a focused proof of the finite transport argument; a general Prékopa–Leindler formalization is not required.

## 1. Exact layer-cake APIs

Source: [MeasureTheory/Integral/Layercake.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Layercake.lean), blob `4f8b92fe2c989e545685934af85102219e873e41`.

For a real-valued function on a measure space, the pinned declarations include:

```lean
MeasureTheory.lintegral_eq_lintegral_meas_lt
  (μ : Measure α)
  (f_nn : 0 ≤ᵐ[μ] f)
  (f_mble : AEMeasurable f μ) :
  ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ =
    ∫⁻ t in Set.Ioi 0, μ {a : α | t < f a}
```

and the Bochner-integral form:

```lean
MeasureTheory.Integrable.integral_eq_integral_meas_lt
  (f_intble : Integrable f μ)
  (f_nn : 0 ≤ᵐ[μ] f) :
  ∫ ω, f ω ∂μ =
    ∫ t in Set.Ioi 0, μ.real {a : α | t < f a}
```

The same file provides the non-strict versions and the bounded-interval statement
`Integrable.integral_eq_integral_Ioc_meas_le`. The strict version matches the reviewed proof directly; no conversion of jump-level conventions is needed.

For finite types, the remaining conversion APIs are:

```lean
MeasureTheory.integral_count [Fintype X] (f : X → E) :
  ∫ x, f x ∂Measure.count = ∑ a, f a

MeasureTheory.Measure.count_apply_finset
  [MeasurableSingletonClass α] (s : Finset α) :
  Measure.count (↑s : Set α) = s.card
```

Their ambient hypotheses are the usual measurable-singleton, complete normed real vector-space hypotheses for the integral, specialized here to real-valued functions. A finite type can be given the discrete measurable space `⊤` locally in the proof.

Integrability is supplied by:

```lean
MeasureTheory.Integrable.of_finite
  [Finite α] [MeasurableSingletonClass α] [IsFiniteMeasure μ] :
  Integrable f μ
```

The counting-measure file includes `Measure.count.isFiniteMeasure [Finite α]`.

## 2. Concrete helper candidate

Git blob in math-work:

`568cc722eb7f90083555c0ce26c42359e251852d`

This is a 54-line, two-declaration Lean candidate importing canonical Erdős 661. It has complete proof bodies, but has not been compiled. Its declarations are:

- `Fleet661.finite_sum_eq_integral_card_strict_superlevel`
- `Fleet661.finite_sum_sq_eq_integral_card_strict_superlevel`

The first states, for finite α and pointwise nonnegative f:

```lean
(∑ a, f a) =
  ∫ t in Set.Ioi (0 : ℝ),
    (((Finset.univ : Finset α).filter
      (fun a => t < f a)).card : ℝ)
```

The second applies it to `fun a => f a ^ 2`, requiring no sign assumption on f.

The proof installs the discrete measurable space locally, applies the pinned Bochner layer-cake theorem under counting measure, and rewrites each counted superlevel set as the coercion of its finite filter. It introduces no transport premise or weighted theorem.

This blob supersedes the initial draft `b3ff23c692e34ddbc5914158408246eb9bcc79db`; the final version uses the project's current `let` instance style.

## 3. Exact transport and change-of-variable APIs

Source: [MeasureTheory/Function/JacobianOneDim.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Function/JacobianOneDim.lean), blob `f4c98d5cea2c7a96a616e5750548f2e59751927b`.

The most useful nonnegative-integral statement is:

```lean
MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
  (hs : MeasurableSet s)
  (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
  (hf : MonotoneOn f s)
  (u : ℝ → ℝ≥0∞) :
  ∫⁻ x in f '' s, u x =
    ∫⁻ x in s, ENNReal.ofReal (f' x) * u (f x)
```

There is also:

```lean
MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
  (hs : MeasurableSet s)
  (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
  (hf : MonotoneOn f s)
  (g : ℝ → E) :
  ∫ x in f '' s, g x =
    ∫ x in s, f' x • g (f x)
```

The injective variants use `abs (f' x)` and `Set.InjOn f s`:

- `lintegral_image_eq_lintegral_abs_deriv_mul`
- `integral_image_eq_integral_abs_deriv_smul`
- `integrableOn_image_iff_integrableOn_abs_deriv_smul`

These theorems require a derivative at every point of the chosen measurable set. For the finite transport proof, take that set to be the open support interval with the finite breakpoint set removed. Its image differs from the full image interval by finitely many points. The existing `Set.Countable.measure_zero` and set-integral congruence APIs handle those discarded points.

This route does not require proving a separate global absolute-continuity theorem for the piecewise transport. One must still construct the transport, prove its monotonicity, identify the finite exceptional set, and verify the derivative formula on the complement.

A useful interval alternative is `integral_Icc_deriv_smul_of_deriv_nonneg`, which assumes continuity on a closed interval and derivative/nonnegativity on its whole open interior. It can be applied to the finitely many smooth pieces if that representation is more convenient.

## 4. Building the finite transport with available APIs

A compact representation for the normalized cumulative functions is:

```text
U(s) = sum_x min(s, f(x)^2)
V(r) = sum_y min(r, g(y)^2)
```

on their nonnegative support intervals. This is exactly the cumulative survival function, but its continuity and local affine behavior can be proved directly from finite sums and min. The endpoint values are 0 and 1 after normalization. Strict increase before the maximum support level follows from one coordinate attaining that maximum, while all remaining min terms are monotone.

Available primary APIs for turning this into a transport are:

1. `ContinuousOn.image_Icc_of_monotoneOn`:
   ```lean
   (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
   (hmono : MonotoneOn f (Set.Icc a b)) :
   f '' Set.Icc a b = Set.Icc (f a) (f b)
   ```

2. `OrderIso.ofSurjective`, applied to the order embedding obtained from the strictly monotone restricted cumulative function. This packages its inverse on the compact interval.

3. `OrderIso.continuous` and `OrderIso.toHomeomorph`, including continuity of the inverse order isomorphism.

4. `HasDerivAt.of_comp_left`, from `Analysis/Calculus/Deriv/Inverse.lean`:
   ```lean
   (hst : ContinuousAt g a)
   (hf : HasDerivAt f f' (g a))
   (hh : HasDerivAt h h' a)
   (hf' : f' ≠ 0)
   (hcomp : f ∘ g =ᶠ[𝓝 a] h) :
   HasDerivAt g (h' / f') a
   ```

   Applied to V composed with T equals U, this gives
   T'(s)=F(s)/G(T(s)) without assuming differentiability of T in advance.

5. `HasDerivAt.sqrt`, from `Analysis/SpecialFunctions/Sqrt.lean`:
   ```lean
   (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
   HasDerivAt (fun y => Real.sqrt (f y))
     (f' / (2 * Real.sqrt (f x))) x
   ```

   This supplies the derivative of z(s)=sqrt(s*T(s)) at positive interior points.

The finite exceptional set consists of source squared-weight levels, preimages of target squared-weight levels, and support endpoints. Strict monotonicity controls these preimages. The derivative inequality z'(s)≥sqrt(T'(s)) is elementary real algebra once the positive denominators have been recorded.

No general quantile transport theorem was located or required. The inspected `Probability/CDF.lean` packages cumulative distribution functions as Stieltjes functions and identifies their measures; it does not provide the needed inverse-density transport as an immediately applicable theorem.

## 5. Precise remaining weighted gap

The missing formal ingredient can be scoped to the following finite class:

- F and G are survival counts of finite families of nonnegative weights.
- H is the survival count of a finite family of nonnegative color caps.
- For all positive s,r,
  H(sqrt(s*r))≥κ*sqrt(F(s)*G(r)).
- The desired conclusion is the corresponding integral inequality.

The reviewed ordinary proof establishes this. The present source candidate establishes only the two finite layer-cake identities. It does not construct T, prove the change-of-variable inequality, or discharge the weighted implication.

A minimal sequence of formal milestones is:

1. Check the two finite layer-cake identities.
2. Formalize the finite cumulative min sums, support endpoints, and strict monotonicity.
3. Construct the interval order isomorphism T and prove its derivative formula outside a finite set.
4. Prove the geometric-mean derivative inequality and apply the one-dimensional Jacobian theorem on the exceptional-set complement.
5. Package the finite set-to-weight transfer, with normalization and the zero-norm cases.
6. Prove finite tensorization and then the CRT adapter.

The set-to-weight target can avoid defining a fiberwise maximum entirely. Use the equivalent cap form: for nonnegative f,g,h satisfying

```text
f(x)*g(y) ≤ h(Phi(x,y))  for every x,y,
```

prove

```text
(sum_x f(x)^2)*(sum_y g(y)^2)
  ≤ M^2*(sum_c h(c))^2.
```

The actual max-per-color function satisfies this cap hypothesis. This squared form also simplifies the finite tensorization proof by avoiding division by the second factor's constant.

## 6. Conditional tensorization can be separated from the weighted gap

There is a purely finite formalization route once the first factor's weighted cap theorem is supplied as an explicit hypothesis.

For arbitrary correlated masks A⊂X1×X2 and B⊂Y1×Y2, and their exact product-map palette D:

- Set f(x)=sqrt(card A_x) and g(y)=sqrt(card B_y).
- Set h(c)=M2*card D_c.
- The second factor's unweighted inequality, plus the inclusion of its fiber palette in D_c, gives f(x)*g(y)≤h(Phi1(x,y)).
- Apply the first factor's weighted cap theorem.
- The existing fiber-sum cardinality identities give sum f²=card A, sum g²=card B, and sum h=M2*card D.

The result has constant M1*M2 and uses the cardinality of the actual correlated palette D. It makes no replacement by the product of projection cardinalities.

Such a theorem would be a valid conditional Lean milestone. It would not establish the arbitrary-correlated CRT bound from unweighted local hypotheses until the finite weighted-transfer lemma is proved. That distinction must remain visible in the declaration signature and any verification receipt.

The existing Fleet661 `verticalFiber`, `verticalFiber_card`, and `sum_verticalFiber_card` lemmas already provide the finite cardinality bookkeeping. Generic palette membership should be stated independently of DecidableEq instances, following `mem_ringProductPalette_iff`.

## 7. CRT algebra itself is available

Source: [Data/ZMod/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Data/ZMod/Basic.lean), blob `9049c491aa452af92b1833707270bc914c7d0d4e`.

The exact API is:

```lean
ZMod.chineseRemainder {m n : ℕ} (h : m.Coprime n) :
  ZMod (m * n) ≃+* ZMod m × ZMod n
```

Map the two point coordinates by this ring equivalence, then regroup them as
((x mod m,y mod m),(x mod n,y mod n)). Ring-homomorphism preservation of subtraction and multiplication gives the componentwise product-distance identity. Injectivity preserves both mask cardinalities, and the induced bijection on color sets preserves the exact palette cardinality.

Thus the CRT algebra is not the unproved analytic step. The unresolved formal implication is the weighted extension that permits tensorization of correlated masks.

## 8. Pinned source receipt

All files in this table were read at the exact Mathlib pin, not merely located on the default branch.

| Source path | Git blob SHA |
| --- | --- |
| Mathlib.lean | e5c0e22680d50c6bd8826b0b6bbb57e300473551 |
| Mathlib/MeasureTheory/Integral/Layercake.lean | 4f8b92fe2c989e545685934af85102219e873e41 |
| Mathlib/MeasureTheory/Integral/Bochner/SumMeasure.lean | a34b52e13c7423c92f5a9953bfadfc41ca179c03 |
| Mathlib/MeasureTheory/Measure/Count.lean | ab77e21937e97de6aa2be990517b1ea3888f5456 |
| Mathlib/MeasureTheory/Function/L1Space/Integrable.lean | 5895b55e6d15c6b006c03eba868bb5c418858fe2 |
| Mathlib/MeasureTheory/Function/JacobianOneDim.lean | f4c98d5cea2c7a96a616e5750548f2e59751927b |
| Mathlib/Topology/Order/IntermediateValue.lean | c860a7b10030ec0bf2c28afa03b46bd489adb2f7 |
| Mathlib/Order/Hom/Basic.lean | c67d0ab956210799fa8552258c894af3aac9bce7 |
| Mathlib/Topology/Order/MonotoneContinuity.lean | 35c632f5aff769ab65dd5fc79636d9b2f644a519 |
| Mathlib/Analysis/Calculus/Deriv/Inverse.lean | 4ca6d75a836c94e9a169fe9b3fc5876adedd4010 |
| Mathlib/Analysis/SpecialFunctions/Sqrt.lean | 97eb457d12cd8d572257fca6f330c5b3788f7dd9 |
| Mathlib/Analysis/Convex/Integral.lean | be148750016be08ef700943e07625b11d479053b |
| Mathlib/Analysis/Convex/Measure.lean | 0f3bba71c8680541a84c058f19ecf98c97d4ac0f |
| Mathlib/Probability/CDF.lean | ec6345bbd532f6a1f1584dc4cac681586f713ed5 |
| Mathlib/Data/ZMod/Basic.lean | 9049c491aa452af92b1833707270bc914c7d0d4e |

No custom axiom, imported Prékopa–Leindler assumption, or completed CRT claim is introduced by this audit.
