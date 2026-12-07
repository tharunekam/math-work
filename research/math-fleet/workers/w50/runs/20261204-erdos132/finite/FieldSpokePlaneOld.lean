import FieldSpokePlaneTrial

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane)

private theorem map_getD {α β : Type*} (xs : List α) (f : α → β) (d : α) (e : β)
    {i : Nat} (inside : i<xs.length) : (xs.map f).getD i e=f (xs.getD i d) := by
  induction xs generalizing i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using inside)

/-- Three old measured radii at a certified anchor triangle synthesize the
oldTrial inputs and discharge its exact first-radius equality test. -/
theorem recognized_old {r : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (chart : Chart r s t x) (site : Exterior r s t D x p)
    {a b c : Nat} (ab : a<b) (bc : b<c) (cn : c<r.n) (listed : (a,b,c)∈r.old)
    (noncol : determinant (x a) (x b) (x c)≠0)
    {i j k : Nat} (hi : i<4) (hj : j<4) (hk : k<4)
    (pa : Represents r.m t (r.palette.getD i zero) (length s (x a) p))
    (pb : Represents r.m t (r.palette.getD j zero) (length s (x b) p))
    (pc : Represents r.m t (r.palette.getD k zero) (length s (x c) p)) :
    InMeasuredGroup r s t D x p := by
  have an : a<r.n := by omega
  have bn : b<r.n := by omega
  let f := frame r a b c
  let u := add f.A (sub (r.palette.getD i zero) (r.palette.getD j zero))
  let v := add f.C (sub (r.palette.getD i zero) (r.palette.getD k zero))
  obtain ⟨hA,hC,hT,hG⟩ := represents_frame chart.root chart.realizes an bn cn
  have hu : Represents r.m t u (projection s (x a) (x b) p) := by
    apply (hA.plus (pa.minus pb)).congr
    dsimp only [projection]
    ring
  have hv : Represents r.m t v (projection s (x a) (x c) p) := by
    apply (hC.plus (pa.minus pc)).congr
    dsimp only [projection]
    ring
  have four : r.palette.length=4 := by
    have h := chart.checked
    unfold Model.check at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    tauto
  have size : i<r.palette.length := by omega
  have idx : f.radii.getD i zero=mul r.m f.G (r.palette.getD i zero) :=
    map_getD r.palette (mul r.m f.G) zero zero size
  have sr := (represents_radius chart.root hA hC hT hu hv).congr
    (radius_identity s (x a) (x b) (x c) p)
  have pr := Represents.times chart.root hG pa
  have same : radiusNumerator r f u v=f.radii.getD i zero := by
    rw [idx]
    exact eval_injective chart.root chart.irreducible sr.1 pr.1 (sr.2.trans pr.2.symm)
  have nz : f.G≠zero := by
    intro eq
    have bad : eval f.G t=gram s (x a) (x b) (x c) := hG.2
    rw [eq] at bad
    exact gram_ne_zero chart.nonzero noncol (by simpa [zero,constant,eval] using bad.symm)
  apply recognized_trial chart site an bn cn noncol hu hv (some i)
  · change decide (radiusNumerator r f u v≠f.radii.getD i zero)=false
    simp [same]
  · exact (accepted_trials chart.checked ab bc cn nz).2 listed i hi j hj k hk

/-- Positive distances to old core sites produce an index and a reduced coefficient
for each occurrence in the evaluated old palette. -/
theorem index_of_old {r : Model} {t d : ℝ} (four : r.palette.length=4)
    (closed : ∀ z∈r.palette, Closed r.m z)
    (occurs : d∈r.palette.map (fun v => eval v t)) :
    ∃ i<4, Represents r.m t (r.palette.getD i zero) d := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp occurs
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp hz
  refine ⟨i,by omega,?_⟩
  have e : r.palette.getD i zero=z := by simpa [List.getD_eq_getElem?_getD,hi] using ei
  rw [e]
  exact ⟨closed z hz,eq⟩

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.recognized_old
#print axioms Erdos132.FieldSpoke.PlaneFrame.index_of_old
