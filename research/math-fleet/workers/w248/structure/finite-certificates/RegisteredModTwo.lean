import RegisteredDistance
import ModTwo

open scoped MatrixGroups

namespace MO515077.RegisteredModTwo

open OMA.S_mo_515077 ModTwo RegisteredDistance DistanceCertificate

private abbrev G := SL(2, ZMod 2)

private def data : Vertex → Matrix (Fin 2) (Fin 2) (ZMod 2)
  | .one => !![1,0;0,1]
  | .s => !![0,1;1,0]
  | .t => !![1,1;0,1]
  | .st => !![0,1;1,1]
  | .ts => !![1,1;1,0]
  | .sts => !![1,0;1,1]

private def rep (v : Vertex) : G :=
  ⟨data v, by cases v <;> simp [data, Matrix.det_fin_two] <;> decide⟩

private def pick (a b c d : ZMod 2) : Vertex :=
  if a = 0 then (if d = 0 then .s else .st)
  else if b = 0 then (if c = 0 then .one else .sts)
  else if c = 0 then .t else .ts

private def read (g : G) : Vertex := pick (g 0 0) (g 0 1) (g 1 0) (g 1 1)

private theorem read_rep (v : Vertex) : read (rep v) = v := by cases v <;> decide

private theorem entries : ∀ a b c d : ZMod 2, a*d-b*c = 1 →
    let m := data (pick a b c d)
    m 0 0 = a ∧ m 0 1 = b ∧ m 1 0 = c ∧ m 1 1 = d := by decide

private theorem rep_read (x : G) : rep (read x) = x := by
  have hx : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using x.property
  have h := entries _ _ _ _ hx
  obtain ⟨h00,h01,h10,h11⟩ := h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private abbrev S : G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) ModularGroup.S
private abbrev T : G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) ModularGroup.T

private theorem mulS (v : Vertex) : S * rep v = rep (leftS v) := by
  cases v <;> apply Matrix.SpecialLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide

private theorem mulT (v : Vertex) : T * rep v = rep (leftT v) := by
  cases v <;> apply Matrix.SpecialLinearGroup.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;> decide

private theorem involS : S⁻¹ = S := by
  apply inv_eq_of_mul_eq_one_left
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem involT : T⁻¹ = T := by
  apply inv_eq_of_mul_eq_one_left
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem letters (a : G) : a ∈ generators 2 ↔ a = S ∨ a = T := by
  change a ∈ ({S,S⁻¹,T,T⁻¹} : Set G) ↔ _
  simp [involS, involT]

private theorem edge_iff (x y : G) :
    RegisteredDistance.edge 2 x y ↔ adj (read x) (read y) := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases (letters _).mp ha with rfl | rfl
    · left
      calc
        leftS (read x) = read (rep (leftS (read x))) := (read_rep _).symm
        _ = read (S*x) := by rw [← mulS, rep_read]
    · right
      calc
        leftT (read x) = read (rep (leftT (read x))) := (read_rep _).symm
        _ = read (T*x) := by rw [← mulT, rep_read]
  · rintro (h | h)
    · refine ⟨S, (letters _).mpr (Or.inl rfl), ?_⟩
      calc
        S*x = S*rep (read x) := by rw [rep_read]
        _ = rep (leftS (read x)) := mulS _
        _ = y := by rw [h, rep_read]
    · refine ⟨T, (letters _).mpr (Or.inr rfl), ?_⟩
      calc
        T*x = T*rep (read x) := by rw [rep_read]
        _ = rep (leftT (read x)) := mulT _
        _ = y := by rw [h, rep_read]

private theorem rep_one : rep .one = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> decide

private theorem actual : Certificate 1 (RegisteredDistance.edge 2) (fun x => label (read x)) where
  start := by rw [← rep_one, read_rep]; rfl
  zero := by
    intro x h
    have he := ModTwo.certificate.zero (read x) h
    calc
      x = rep (read x) := (rep_read _).symm
      _ = 1 := by rw [he, rep_one]
  bound := fun x y h => ModTwo.certificate.bound _ _ ((edge_iff x y).mp h)
  previous := by
    intro y d h
    obtain ⟨v,hv,he⟩ := ModTwo.certificate.previous _ d h
    refine ⟨rep v, by simpa only [read_rep] using hv, (edge_iff _ _).mpr ?_⟩
    simpa only [read_rep] using he

private instance : Fintype Vertex where
  elems := {.one,.s,.t,.st,.ts,.sts}
  complete := by intro v; cases v <;> decide

private theorem count_card (d : ℕ) : Nat.card {v : Vertex // label v = d} = count d := by
  by_cases h : d ≤ 3
  · interval_cases d <;> rw [Nat.card_eq_fintype_card] <;> decide
  · have high : 4 ≤ d := by omega
    letI : IsEmpty {v : Vertex // label v = d} := ⟨by
      rintro ⟨v,hv⟩
      cases v <;> simp only [label] at hv <;> omega⟩
    rw [ModTwo.extinct high]
    exact Nat.card_of_isEmpty

theorem layers (d : ℕ) : layerSize 2 d = count d := by
  rw [RegisteredDistance.layerSize_eq_card actual]
  let e : {x : G // label (read x) = d} ≃ {v : Vertex // label v = d} :=
    { toFun := fun x => ⟨read x.val, x.property⟩
      invFun := fun v => ⟨rep v.val, by simpa only [read_rep] using v.property⟩
      left_inv := fun x => Subtype.ext (rep_read x.val)
      right_inv := fun v => Subtype.ext (read_rep v.val) }
  exact (Nat.card_congr e).trans (count_card d)

theorem values : [layerSize 2 0,layerSize 2 1,layerSize 2 2,layerSize 2 3] = [1,2,2,1] := by
  simpa only [layers] using ModTwo.counts

theorem unimodal : ∃ peak : ℕ, (∀ d < peak, layerSize 2 d ≤ layerSize 2 (d+1)) ∧
    (∀ d ≥ peak, layerSize 2 (d+1) ≤ layerSize 2 d) := by
  exact ⟨1, by simpa only [layers] using ModTwo.peak⟩

#print axioms layers
#print axioms values
#print axioms unimodal

end MO515077.RegisteredModTwo
