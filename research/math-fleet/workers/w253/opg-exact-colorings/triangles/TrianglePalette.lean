import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import TriangleDirections

namespace Erickson.TriangleDirections
open Finset

/-- A nonbackground edge in the cyclic layers has its unique direction as its color. -/
noncomputable def marker {L e d : ℕ} (hd : d ≤ L) (x y : Side L e) : Option (Fin d) :=
  open Classical in
  if a : ∃ h : Fin d, label (Fin.castLE hd h) x=label (Fin.castLE hd h) y
  then some a.choose else none

theorem marker_hit {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) {x y : Side L e}
    (xy : x≠y) (h : Fin d) (same : label (Fin.castLE hd h) x=label (Fin.castLE hd h) y) :
    marker hd x y=some h := by
  classical
  have ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y := ⟨h,same⟩
  simp only [marker,dif_pos ex,Option.some.injEq]
  have direction := unique_direction odd x y xy _ _ ex.choose_spec same
  exact Fin.ext (congrArg (fun t : Fin L => t.val) direction)

theorem marker_symmetric {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (x y : Side L e) :
    marker hd x y=marker hd y x := by
  classical
  by_cases xy : x=y
  · subst y; rfl
  by_cases ex : ∃ g : Fin d, label (Fin.castLE hd g) x=label (Fin.castLE hd g) y
  · obtain ⟨h,same⟩ := ex
    rw [marker_hit odd hd xy h same,marker_hit odd hd (Ne.symm xy) h same.symm]
  · have ey : ¬∃ g : Fin d, label (Fin.castLE hd g) y=label (Fin.castLE hd g) x := by
      rintro ⟨g,gg⟩
      exact ex ⟨g,gg.symm⟩
    simp [marker,ex,ey]

noncomputable def markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) : Finset (Fin d) :=
  open Classical in
  (((T ×ˢ T).filter fun xy => xy.1≠xy.2).image fun xy => marker hd xy.1 xy.2).eraseNone

theorem mem_markersSeen {L e d : ℕ} (hd : d ≤ L) (T : Finset (Side L e)) (h : Fin d) :
    h∈markersSeen hd T ↔ ∃ x∈T, ∃ y∈T, x≠y ∧ marker hd x y=some h := by
  classical
  simp only [markersSeen,mem_eraseNone,mem_image,mem_filter,mem_product,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩
    exact ⟨x,hx,y,hy,ne,eq⟩
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    exact ⟨x,y,⟨⟨hx,hy⟩,ne⟩,eq⟩

/-- The L+e labels force two selected vertices to reveal each marker. -/
theorem all_markers_seen {L e d : ℕ} (odd : L%2=1) (hd : d ≤ L) (T : Finset (Side L e))
    (large : L+e < T.card) : markersSeen hd T=univ := by
  classical
  apply eq_univ_of_forall
  intro h
  let f := label (e:=e) (Fin.castLE hd h)
  have size : (univ : Finset (Fin L ⊕ Fin e)).card < T.card := by simpa using large
  obtain ⟨x,hx,y,hy,xy,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to size
    (fun x (_ : x∈T) => mem_univ (f x))
  exact (mem_markersSeen hd T h).mpr ⟨x,hx,y,hy,xy,marker_hit odd hd xy h same⟩

#print axioms all_markers_seen
end Erickson.TriangleDirections
