import JointOriginalOrientationCover

namespace OMA.OriginalChartCover
open Finset Classical
open scoped BigOperators

/-- Exceptions on a lower-dimensional projection cost its actual fiber
multiplicity when lifted to the original marked domain. -/
theorem cost_of_projected_exceptions {X Y : Type*} (S : Finset X) (E : Finset Y)
    (π : X → Y) (C : ℕ) (fibers : ∀ y ∈ E, (S.filter (fun x => π x=y)).card ≤ C) :
    (S.filter (fun x => π x ∈ E)).card ≤ E.card*C := by
  classical
  have eq : S.filter (fun x => π x ∈ E) =
      E.biUnion (fun y => S.filter (fun x => π x=y)) := by
    ext x
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨π x,hy,hx,rfl⟩
    · rintro ⟨y,hy,hx,eq⟩
      exact ⟨hx,eq.symm ▸ hy⟩
  rw [eq]
  calc
    _ ≤ ∑ y ∈ E, (S.filter (fun x => π x=y)).card := card_biUnion_le
    _ ≤ ∑ _y ∈ E, C := sum_le_sum fibers
    _ = _ := by simp

/-- For the projection omitting one axis of an actual rectangular
marked domain, its fiber cap is that axis's own side length. -/
theorem actual_axis_fiber_bound {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (S : Finset ((j : I) → X j)) (i : I)
    (y : (j : {j : I // j ≠ i}) → X j.val) :
    (S.filter (fun x => (fun j : {j : I // j ≠ i} => x j.val)=y)).card ≤ Fintype.card (X i) := by
  classical
  let B := S.filter (fun x => (fun j : {j : I // j ≠ i} => x j.val)=y)
  have inj : Function.Injective (fun z : B => z.val i) := by
    intro u v eq
    apply Subtype.ext
    funext j
    by_cases same : j=i
    · subst j
      exact eq
    · have left := congrFun (mem_filter.mp u.property).2 ⟨j,same⟩
      have right := congrFun (mem_filter.mp v.property).2 ⟨j,same⟩
      exact left.trans right.symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

/-- Use each lower-orientation cover on a common marked domain and
retain the product of all list choices with additive original loss.
Changing the list assignment from point to point is allowed. -/
theorem lift_original_orientation_models {I X : Type*} [Fintype I] {Y : I → Type*}
    (S : Finset X) (π : ∀ i, X → Y i) (E : ∀ i, Finset (Y i))
    (cap count : I → ℕ)
    (fibers : ∀ i y, y ∈ E i → (S.filter (fun x => π i x=y)).card ≤ cap i)
    (fits : ∀ i, X → Fin (count i) → Prop)
    (modeled : ∀ i x, x ∈ S → π i x ∉ E i → ∃ a, fits i x a) :
    ∃ R : Finset X, R ⊆ S ∧ R.card ≤ ∑ i, (E i).card*cap i ∧
      Fintype.card ((i : I) → Fin (count i))=∏ i, count i ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ a : (i : I) → Fin (count i), ∀ i, fits i x (a i) := by
  classical
  let bad (i : I) := S.filter (fun x => π i x ∈ E i)
  obtain ⟨R, sub, loss, size, cover⟩ := joint_original_orientations S count bad
    (fun _ => filter_subset _ _) fits (fun i x hx good => modeled i x hx
      (fun h => good (mem_filter.mpr ⟨hx,h⟩)))
  exact ⟨R, sub, loss.trans (sum_le_sum (fun i _ =>
    cost_of_projected_exceptions S (E i) (π i) (cap i) (fibers i))), size, cover⟩

end OMA.OriginalChartCover
