import CongruenceDiameter
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FinCases

namespace Erdos132.RotationDirections

open Erdos132.DiameterArc Erdos132.CongruenceDiameter Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

def coord (p : Plane) : ℂ := ⟨p 0,p 1⟩

theorem coord_injective : Function.Injective coord := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Complex.re h
  have h1 : p 1 = q 1 := congrArg Complex.im h
  ext i
  fin_cases i <;> assumption

noncomputable def direction (F : Subfield ℂ) (p q : Plane) : Submodule F ℂ :=
  Submodule.span F {coord p - coord q}

noncomputable def occupiedDirections (F : Subfield ℂ) (A : Finset Plane) :
    Finset (Submodule F ℂ) := A.offDiag.image (fun e => direction F e.1 e.2)

noncomputable def rotationField (A : Finset Plane) : Subfield ℂ :=
  Subfield.closure {r | ∃ e ∈ A.offDiag, ∃ f ∈ A.offDiag,
    dist e.1 e.2 = dist f.1 f.2 ∧ r = (coord e.1 - coord e.2)/(coord f.1 - coord f.2)}

theorem direction_eq_iff_mem (F : Subfield ℂ) (x y a b : Plane) (hxy : x ≠ y) :
    direction F x y = direction F a b ↔ coord x - coord y ∈ direction F a b := by
  constructor
  · intro h
    rw [←h]
    exact Submodule.mem_span_singleton_self _
  · intro h
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
    have cn : c ≠ 0 := by
      intro cz
      have eq : coord x - coord y = 0 := by simpa [cz] using hc.symm
      exact hxy (coord_injective (sub_eq_zero.mp eq))
    unfold direction
    rw [←hc]
    exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr cn) _

theorem equal_lengths_direction (A : Finset Plane) (e f : Plane × Plane)
    (he : e ∈ A.offDiag) (hf : f ∈ A.offDiag) (hd : dist e.1 e.2 = dist f.1 f.2) :
    direction (rotationField A) e.1 e.2 = direction (rotationField A) f.1 f.2 := by
  let u := coord e.1 - coord e.2
  let v := coord f.1 - coord f.2
  have hv : v ≠ 0 := sub_ne_zero.mpr (fun h => (mem_offDiag.mp hf).2.2 (coord_injective h))
  have hr : u/v ∈ rotationField A := Subfield.subset_closure ⟨e,he,f,hf,hd,rfl⟩
  apply (direction_eq_iff_mem _ _ _ _ _ (mem_offDiag.mp he).2.2).mpr
  apply Submodule.mem_span_singleton.mpr
  refine ⟨⟨u/v,hr⟩,?_⟩
  change (u/v)*v = u
  exact div_mul_cancel₀ u hv

private noncomputable def lengthDirection (F : Subfield ℂ) (A : Finset Plane) (d : ℝ) :
    Submodule F ℂ :=
  if h : ∃ e ∈ A.offDiag, dist e.1 e.2 = d then direction F h.choose.1 h.choose.2 else ⊥

private theorem lengthDirection_agrees (F : Subfield ℂ) (A : Finset Plane)
    (agree : ∀ e ∈ A.offDiag, ∀ f ∈ A.offDiag, dist e.1 e.2 = dist f.1 f.2 →
      direction F e.1 e.2 = direction F f.1 f.2)
    (e : Plane × Plane) (he : e ∈ A.offDiag) :
    lengthDirection F A (dist e.1 e.2) = direction F e.1 e.2 := by
  have h : ∃ a ∈ A.offDiag, dist a.1 a.2 = dist e.1 e.2 := ⟨e,he,rfl⟩
  rw [lengthDirection,dif_pos h]
  exact agree h.choose h.choose_spec.1 e he h.choose_spec.2

theorem card_directions_le_rare (F : Subfield ℂ) (A : Finset Plane)
    (agree : ∀ e ∈ A.offDiag, ∀ f ∈ A.offDiag, dist e.1 e.2 = dist f.1 f.2 →
      direction F e.1 e.2 = direction F f.1 f.2) :
    (occupiedDirections F A).card ≤ (rareDistances A).card := by
  classical
  suffices incl : occupiedDirections F A ⊆ (rareDistances A).image (lengthDirection F A) from
    (card_le_card incl).trans card_image_le
  intro H hH
  obtain ⟨⟨a,b⟩,hab,hline⟩ := mem_image.mp hH
  change direction F a b = H at hline
  let tag := fun x : Plane => H.mkQ (coord x)
  have detect (x) (hx : x ∈ A) (y) (hy : y ∈ A) (hxy : x ≠ y) :
      lengthDirection F A (dist x y) = H ↔ tag x = tag y := by
    have he : (x,y) ∈ A.offDiag := mem_offDiag.mpr ⟨hx,hy,hxy⟩
    have label := lengthDirection_agrees F A agree (x,y) he
    change lengthDirection F A (dist x y) = direction F x y at label
    rw [label]
    change direction F x y = H ↔ (Submodule.Quotient.mk (coord x) : ℂ ⧸ H) = Submodule.Quotient.mk (coord y)
    rw [Submodule.Quotient.eq H,←hline]
    exact direction_eq_iff_mem F x y a b hxy
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
  have same : tag a = tag b := by
    apply (detect a ha b hb hne).mp
    exact (lengthDirection_agrees F A agree (a,b) hab).trans hline
  obtain ⟨d,hd,hg⟩ := exists_rare_of_collision A tag (fun d => lengthDirection F A d = H)
    detect ⟨a,ha,b,hb,hne,same⟩
  exact mem_image.mpr ⟨d,hd,hg⟩

theorem card_rotation_directions_le_rare (A : Finset Plane) :
    (occupiedDirections (rotationField A) A).card ≤ (rareDistances A).card :=
  card_directions_le_rare _ A (fun e he f hf hd => equal_lengths_direction A e f he hf hd)

end Erdos132.RotationDirections

#print axioms Erdos132.RotationDirections.equal_lengths_direction
#print axioms Erdos132.RotationDirections.card_rotation_directions_le_rare
