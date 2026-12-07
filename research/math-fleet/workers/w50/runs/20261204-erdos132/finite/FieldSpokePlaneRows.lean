import FieldSpokePlane

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane)

abbrev Realizes (r : Model) (s t : ℝ) (x : Nat → Plane) : Prop :=
  ∀ i<r.n, ∀ j<r.n, Represents r.m t (edge r i j) (length s (x i) (x j))

theorem represents_frame {r : Model} {s t : ℝ} {x : Nat → Plane}
    (hroot : equation r.m t=0) (data : Realizes r s t x)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n) :
    let f := frame r a b c
    Represents r.m t f.A (length s (x a) (x b)) ∧
    Represents r.m t f.C (length s (x a) (x c)) ∧
    Represents r.m t f.T (projection s (x a) (x b) (x c)) ∧
    Represents r.m t f.G (gram s (x a) (x b) (x c)) := by
  let hA := data a ha b hb
  let hC := data a ha c hc
  let hT := (hA.plus hC).minus (data b hb c hc)
  refine ⟨hA,hC,hT,?_⟩
  apply Represents.congr (Represents.minus ((Represents.times hroot hA hC).scaled 4)
    (Represents.times hroot hT hT))
  dsimp only [gram,projection]
  push_cast
  ring

/-- Numerator attached to the i-th actual core site in the exact field computation. -/
def numAt (r : Model) (a b c i : Nat) (u v S : V) : V :=
  let f := frame r a b c
  let y := edge r a i
  let w := sub (add f.A y) (edge r b i)
  let z := sub (add f.C y) (edge r c i)
  let alpha := sub (scale 2 (mul r.m f.C u)) (mul r.m f.T v)
  let beta := sub (scale 2 (mul r.m f.A v)) (mul r.m f.T u)
  sub (sub (add S (mul r.m f.G y)) (mul r.m alpha w)) (mul r.m beta z)

theorem numerators_eq (r : Model) (a b c : Nat) (u v S : V) :
    numerators r (frame r a b c) u v S =
      (List.range r.n).map (fun i => numAt r a b c i u v S) := by
  simp [numerators,numAt,frame,List.map_map,Function.comp_def]

/-- The exact identify routine sees precisely the scaled physical squared
ranges to the entire original configuration, in their original order. -/
theorem represents_actual_row {r : Model} {s t : ℝ} {x : Nat → Plane}
    (p : Plane) (hroot : equation r.m t=0) (data : Realizes r s t x)
    {a b c i : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n) (hi : i<r.n)
    {u v : V} (hu : Represents r.m t u (projection s (x a) (x b) p))
    (hv : Represents r.m t v (projection s (x a) (x c) p)) :
    let f := frame r a b c
    Represents r.m t (numAt r a b c i u v (radiusNumerator r f u v))
      (gram s (x a) (x b) (x c) * length s p (x i)) := by
  obtain ⟨hA,hC,hT,hG⟩ := represents_frame hroot data ha hb hc
  have hr := (represents_radius hroot hA hC hT hu hv).congr
    (radius_identity s (x a) (x b) (x c) p)
  have hy := data a ha i hi
  exact represents_spoke hroot hA hC hT hu hv hr (Represents.times hroot hG hy)
    ((hA.plus hy).minus (data b hb i hi)) ((hC.plus hy).minus (data c hc i hi))
    (spoke_identity s (x a) (x b) (x c) p (x i))

theorem all_actual_rows {r : Model} {s t : ℝ} {x : Nat → Plane}
    (p : Plane) (hroot : equation r.m t=0) (data : Realizes r s t x)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n)
    {u v : V} (hu : Represents r.m t u (projection s (x a) (x b) p))
    (hv : Represents r.m t v (projection s (x a) (x c) p)) :
    let f := frame r a b c
    let ys := numerators r f u v (radiusNumerator r f u v)
    (∀ z∈ys, Closed r.m z) ∧ ys.map (fun z => eval z t) =
      (List.range r.n).map (fun i => gram s (x a) (x b) (x c)*length s p (x i)) := by
  dsimp only
  rw [numerators_eq]
  constructor
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact (represents_actual_row p hroot data ha hb hc (List.mem_range.mp hi) hu hv).1
  · rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact (represents_actual_row p hroot data ha hb hc (List.mem_range.mp hi) hu hv).2

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.represents_frame
#print axioms Erdos132.FieldSpoke.PlaneFrame.numerators_eq
#print axioms Erdos132.FieldSpoke.PlaneFrame.represents_actual_row
#print axioms Erdos132.FieldSpoke.PlaneFrame.all_actual_rows
