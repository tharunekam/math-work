import FieldSpokePlaneIdentify

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane)

noncomputable def physicalWord (r : Model) (s t : ℝ) (x : Nat → Plane) (p : Plane) : Nat :=
  let old := r.palette.map (fun v => eval v t)
  encode ((List.range r.n).map (fun i =>
    old.findIdx (fun d => decide (d=length s p (x i)))))

private theorem findIdx_on {α : Type*} (xs : List α) (p q : α → Bool)
    (agree : ∀ x∈xs, p x=q x) : xs.findIdx p=xs.findIdx q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findIdx_cons,List.findIdx_cons,agree x (by simp),
      ih (fun y hy => agree y (List.mem_cons_of_mem _ hy))]

theorem findIdx_measured {m : Modulus} {t G d : ℝ} {radii : List V} {z : V}
    {old : List ℝ} (root : equation m t=0) (irr : Irreducible (modulusPoly m))
    (nz : G≠0) (closed : ∀ v∈radii, Closed m v) (zc : Closed m z)
    (palette : radii.map (fun v => eval v t)=old.map (fun a => G*a))
    (physical : eval z t=G*d) :
    radii.findIdx (fun p => decide (p=z))=old.findIdx (fun a => decide (a=d)) := by
  classical
  calc
    _ = (radii.map (fun v => eval v t)).findIdx (fun x => decide (x=G*d)) := by
      rw [List.findIdx_map]
      apply findIdx_on
      intro v hv
      change decide (v=z)=decide (eval v t=G*d)
      by_cases eq : v=z
      · simp [eq,physical]
      · have neq : eval v t≠G*d := fun e =>
          eq (eval_injective root irr (closed v hv) zc (e.trans physical.symm))
        simp [eq,neq]
    _ = _ := by
      rw [palette,List.findIdx_map]
      apply findIdx_on
      intro v _
      change decide (G*v=G*d)=decide (v=d)
      by_cases eq : v=d
      · simp [eq]
      · simp [eq,fun e => eq (mul_left_cancel₀ nz e)]

/-- Anchor and basis choices have no effect on the word supplied to the quota table. -/
theorem word_of_actual {r : Model} {s t : ℝ} {x : Nat → Plane}
    (p : Plane) (root : equation r.m t=0) (irr : Irreducible (modulusPoly r.m))
    (data : Realizes r s t x) (pc : ∀ z∈r.palette, Closed r.m z)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n) (sn : s≠0)
    (noncol : determinant (x a) (x b) (x c)≠0)
    {u v : V} (hu : Represents r.m t u (projection s (x a) (x b) p))
    (hv : Represents r.m t v (projection s (x a) (x c) p)) :
    let f := frame r a b c
    let ys := numerators r f u v (radiusNumerator r f u v)
    encode (labels f.radii ys)=physicalWord r s t x p := by
  obtain ⟨oc,ov⟩ := scaled_palette root data pc ha hb hc
  unfold physicalWord labels
  dsimp only
  rw [numerators_eq,List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have row := represents_actual_row p root data ha hb hc (List.mem_range.mp hi) hu hv
  exact findIdx_measured root irr (gram_ne_zero sn noncol) oc row.1
    (by simpa only [List.map_map,Function.comp_def] using ov) row.2

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.findIdx_measured
#print axioms Erdos132.FieldSpoke.PlaneFrame.word_of_actual
