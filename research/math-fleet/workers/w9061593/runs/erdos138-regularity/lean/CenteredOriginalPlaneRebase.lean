import RebaseSeparateOriginalLaws
import UnwrapCenteredOriginalPlanarCoordinate

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

def centeredOriginalPlaneIndex {P W H : ℕ} (J : ℕ) (z : Fin W × Fin H) : Fin 2 → ZMod P :=
  ![((2*J+z.1.val:ℕ):ZMod P),((2*J+z.2.val:ℕ):ZMod P)]

def centeredOriginalPlaneValue {p P : ℕ} [NeZero P] (J : ℕ)
    (a : Fin 2 → ZMod p) (q : ZMod p) (x : Fin 2 → ZMod P) : Fin 2 → ZMod p :=
  fun i => (a i-(2*J) • q)+(x i).val • q

theorem centered_original_plane_value_at_index {p P W H J : ℕ} [NeZero P]
    (jp : 0<J) (lo : 24*J≤P) (wcap : W≤2*J) (hcap : H≤2*J)
    (a : Fin 2 → ZMod p) (q : ZMod p) (z : Fin W × Fin H) :
    centeredOriginalPlaneValue J a q (centeredOriginalPlaneIndex (P:=P) J z)=
      ![a 0+z.1.val • q,a 1+z.2.val • q] := by
  have lx : 2*J+z.1.val<P := by have := z.1.isLt; omega
  have ly : 2*J+z.2.val<P := by have := z.2.isLt; omega
  funext i
  fin_cases i <;> simp [centeredOriginalPlaneValue,centeredOriginalPlaneIndex,
    ZMod.val_natCast_of_lt lx,ZMod.val_natCast_of_lt ly,add_nsmul] <;> abel

theorem centered_original_plane_index_values {P W H J : ℕ} [NeZero P]
    (jp : 0<J) (lo : 24*J≤P) (wcap : W≤2*J) (hcap : H≤2*J)
    (z : Fin W × Fin H) : ∀ i : Fin 2,
      ((centeredOriginalPlaneIndex (P:=P) J z) i).val=2*J+(![z.1.val,z.2.val] : Fin 2 → ℕ) i := by
  intro i
  have lx : 2*J+z.1.val<P := by have := z.1.isLt; omega
  have ly : 2*J+z.2.val<P := by have := z.2.isLt; omega
  fin_cases i <;> simp [centeredOriginalPlaneIndex,ZMod.val_natCast_of_lt lx,ZMod.val_natCast_of_lt ly]

/-- Rebase a short original marked plane at the offset 2J in the
auxiliary prime. The cardinality and all six-term coordinate laws refer
to exactly the original marked directions. The two references use
independent input and output primes. -/
theorem centered_original_plane_rebase {p P W H J : ℕ} [NeZero P]
    {V : Type*} [AddCommGroup V] (jp : 0<J) (lo : 24*J≤P)
    (wcap : W≤2*J) (hcap : H≤2*J) (T : Finset (Fin W × Fin H))
    (a : Fin 2 → ZMod p) (q : ZMod p) (D : Set (Fin 2 → ZMod p)) (F : (Fin 2 → ZMod p) → V)
    (inside : ∀ z ∈ T, (![a 0+z.1.val • q,a 1+z.2.val • q] : Fin 2 → ZMod p) ∈ D)
    (laws : ∀ i w, IsAddFreimanHom 6 {v | Function.update w i v ∈ D} Set.univ
      (fun v => F (Function.update w i v))) :
    let A := T.image (centeredOriginalPlaneIndex (P:=P) J)
    A.card=T.card ∧
    (∀ x ∈ A, ∀ i, 2*J≤(x i).val ∧ (x i).val<4*J) ∧
    ∀ i w, IsAddFreimanHom 6 {v | Function.update w i v ∈ A} Set.univ
      (fun v => F (centeredOriginalPlaneValue J a q (Function.update w i v))) := by
  classical
  intro A
  have vals := centered_original_plane_index_values jp lo wcap hcap
  have inj : Function.Injective (centeredOriginalPlaneIndex (P:=P) (W:=W) (H:=H) J) := by
    intro z t eq
    have e (i : Fin 2) := congrArg (fun x : Fin 2 → ZMod P => (x i).val) eq
    have u := e 0
    have v := e 1
    change ((centeredOriginalPlaneIndex (P:=P) J z) 0).val=((centeredOriginalPlaneIndex (P:=P) J t) 0).val at u
    change ((centeredOriginalPlaneIndex (P:=P) J z) 1).val=((centeredOriginalPlaneIndex (P:=P) J t) 1).val at v
    rw [vals z 0,vals t 0] at u
    rw [vals z 1,vals t 1] at v
    exact Prod.ext (Fin.ext (Nat.add_left_cancel u)) (Fin.ext (Nat.add_left_cancel v))
  have bounds (x) (hx : x ∈ A) (i : Fin 2) : 2*J≤(x i).val ∧ (x i).val<4*J := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [vals z i]
    have zx := z.1.isLt
    have zy := z.2.isLt
    fin_cases i <;> simp <;> omega
  refine ⟨card_image_of_injective _ inj,bounds,?_⟩
  exact rebase_separate_original_laws D F laws (A : Set _) (fun i => a i-(2*J) • q) (fun _ => q)
    (fun _ => 4*J-1) (fun _ => by omega) (fun x hx i => by have h := (bounds x hx i).2; omega)
    (fun x hx => by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      change centeredOriginalPlaneValue J a q (centeredOriginalPlaneIndex J z) ∈ D
      rw [centered_original_plane_value_at_index jp lo wcap hcap]
      exact inside z hz)

end E138Regularity.PhysicalProbeSampling
