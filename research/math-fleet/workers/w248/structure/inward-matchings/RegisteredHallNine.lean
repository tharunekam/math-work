import OMAStatements.S_mo_515077
import HallNine

open scoped MatrixGroups

namespace MO515077.RegisteredHallNine

open HallNine OMA.S_mo_515077

abbrev G := SL(2, ZMod 9)

def coords (x : G) : Mat := ⟨x 0 0,x 0 1,x 1 0,x 1 1⟩

private theorem coord_inj : Function.Injective coords := by
  intro x y h
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Mat.a h
  · exact congrArg Mat.b h
  · exact congrArg Mat.c h
  · exact congrArg Mat.d h

private theorem coord_one : coords 1 = one := by decide

private abbrev S : G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 9)) ModularGroup.S
private abbrev T : G := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 9)) ModularGroup.T

def gen : Letter → G
  | .s => S
  | .si => S⁻¹
  | .t => T
  | .ti => T⁻¹

private theorem gen_mem (j : Letter) : gen j ∈ generators 9 := by
  cases j <;> simp [generators,gen,S,T]

private theorem all_gens {x : G} (h : x ∈ generators 9) : ∃ j, x = gen j := by
  change x ∈ ({S,S⁻¹,T,T⁻¹} : Set G) at h
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with h|h|h|h
  · exact ⟨.s,h⟩
  · exact ⟨.si,h⟩
  · exact ⟨.t,h⟩
  · exact ⟨.ti,h⟩

private def mulCoords (p q : Mat) : Mat :=
  ⟨p.a*q.a+p.b*q.c,p.a*q.b+p.b*q.d,p.c*q.a+p.d*q.c,p.c*q.b+p.d*q.d⟩

private def residue (a : ZMod 9) : Fin 9 := a

private theorem residue_add : ∀ a b : ZMod 9, residue (a+b) = residue a + residue b := by
  decide

private theorem residue_mul : ∀ a b : ZMod 9, residue (a*b) = residue a * residue b := by
  decide

private theorem coords_mul (g h : G) : coords (g*h) = mulCoords (coords g) (coords h) := by
  let read (x : G) : Mat := ⟨residue (x 0 0), residue (x 0 1), residue (x 1 0), residue (x 1 1)⟩
  change read (g*h) = mulCoords (read g) (read h)
  simp only [read, mulCoords, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, residue_add, residue_mul] <;> rfl'

private def genCoords : Letter → Mat
  | .s => ⟨0,8,1,0⟩
  | .si => ⟨0,1,8,0⟩
  | .t => ⟨1,1,0,1⟩
  | .ti => ⟨1,8,0,1⟩

private theorem coords_gen (j : Letter) : coords (gen j) = genCoords j := by
  cases j <;> decide

private theorem mult_neg (x : Fin 9) : x*8 = -x := by
  revert x
  decide

private theorem add_neg (x y : Fin 9) : -x+y = y-x := by
  revert x y
  decide

theorem coords_step (x : G) (j : Letter) : coords (x*gen j) = step j (coords x) := by
  rw [coords_mul,coords_gen]
  generalize coords x = p
  cases j <;> cases p <;> simp [mulCoords,genCoords,step,mult_neg,add_neg]

private theorem append {g : G} {k : ℕ} (w : HasWordOfLength 9 g k) (j : Letter) :
    HasWordOfLength 9 (g*gen j) (k+1) := by
  obtain ⟨v, hv, letters, prod⟩ := w
  refine ⟨v++[gen j], by simp [hv], ?_, by simp [List.prod_append,prod]⟩
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · exact letters x h
  · simpa only [List.mem_singleton.mp h] using gen_mem j

private theorem scan (w : List G) (letters : ∀ x ∈ w, x ∈ generators 9) (g : G) :
    Walk (coords g) (coords (g*w.prod)) w.length := by
  induction w generalizing g with
  | nil => simpa using (OppositeParity.Word.empty (E := fun x y : Mat => y ∈ nbr x) (root := coords g))
  | cons a v ih =>
    obtain ⟨j,rfl⟩ := all_gens (letters a (List.mem_cons_self ..))
    have e : coords (g*gen j) ∈ nbr (coords g) := by rw [coords_step]; exact mem_nbr _ _
    have edge := OppositeParity.Word.extend (OppositeParity.Word.empty
      (E := fun x y : Mat => y ∈ nbr x) (root := coords g)) e
    have rest := ih (fun x hx => letters x (List.mem_cons_of_mem _ hx)) (g*gen j)
    simpa only [List.length_cons,List.prod_cons,mul_assoc,Nat.zero_add,Nat.one_add] using
      MeetInMiddle.join edge rest

theorem registered_iff {g : G} {k : ℕ} : HasWordOfLength 9 g k ↔ Walk one (coords g) k := by
  constructor
  · rintro ⟨w,rfl,letters,rfl⟩
    simpa only [one_mul,coord_one] using scan w letters 1
  · intro h
    have lift {q : Mat} {d : ℕ} (path : Walk one q d) :
        ∃ x : G, coords x = q ∧ HasWordOfLength 9 x d := by
      induction path with
      | empty => exact ⟨1,coord_one,[],rfl,by simp,rfl⟩
      | @extend u v d _ hv ih =>
        obtain ⟨x,hx,wx⟩ := ih
        have liftStep (j : Letter) :
            ∃ z : G, coords z = step j u ∧ HasWordOfLength 9 z (d+1) :=
          ⟨x*gen j,by rw [coords_step,hx],append wx j⟩
        simp only [nbr,List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl|rfl|rfl|rfl <;> exact liftStep _
    obtain ⟨x,hx,wx⟩ := lift h
    exact coord_inj hx ▸ wx

def signedMatrix (a b c d : ZMod 9) (h : a*d-b*c=1) : G :=
  ⟨!![a,b;c,d],by simpa [Matrix.det_fin_two] using h⟩

def X₁ := signedMatrix 1 3 4 4 (by decide)
def X₂ := signedMatrix 2 8 0 5 (by decide)
def X₃ := signedMatrix 7 1 0 4 (by decide)
def Y₁ := signedMatrix 1 2 4 0 (by decide)
def Y₂ := signedMatrix 8 7 5 0 (by decide)

def Sphere (x : G) (d : ℕ) := HasWordOfLength 9 x d ∧ ∀ k < d, ¬ HasWordOfLength 9 x k

theorem sphere_iff {x : G} {d : ℕ} : Sphere x d ↔ At (coords x) d := by
  simp only [Sphere,At,registered_iff]

theorem exact_five : Sphere X₁ 9 ∧ Sphere X₂ 9 ∧ Sphere X₃ 9 ∧ Sphere Y₁ 8 ∧ Sphere Y₂ 8 :=
  ⟨sphere_iff.mpr exact_x₁,sphere_iff.mpr exact_x₂,sphere_iff.mpr exact_x₃,
    sphere_iff.mpr exact_y₁,sphere_iff.mpr exact_y₂⟩

def Predecessor (x y : G) := ∃ a ∈ generators 9, y=x*a

theorem only_two {x y : G} (hx : x=X₁ ∨ x=X₂ ∨ x=X₃) (hy : Sphere y 8)
    (stepxy : Predecessor x y) : y=Y₁ ∨ y=Y₂ := by
  obtain ⟨a,ha,rfl⟩ := stepxy
  obtain ⟨j,rfl⟩ := all_gens ha
  have m : coords (x*gen j) ∈ nbr (coords x) := by
    rw [coords_step]
    exact mem_nbr _ _
  have upper : coords x=x₁ ∨ coords x=x₂ ∨ coords x=x₃ := by
    rcases hx with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases neighbors_at_eight upper m ((sphere_iff.mp hy).1) with h|h
  · exact Or.inl (coord_inj h)
  · exact Or.inr (coord_inj h)

theorem no_inward_matching (f : G → G)
    (valid : ∀ x, Sphere x 9 → Sphere (f x) 8 ∧ Predecessor x (f x)) :
    ¬ Set.InjOn f {x | Sphere x 9} := by
  intro inj
  obtain ⟨h₁,h₂,h₃,_,_⟩ := exact_five
  have e₁ := only_two (Or.inl rfl) (valid X₁ h₁).1 (valid X₁ h₁).2
  have e₂ := only_two (Or.inr (Or.inl rfl)) (valid X₂ h₂).1 (valid X₂ h₂).2
  have e₃ := only_two (Or.inr (Or.inr rfl)) (valid X₃ h₃).1 (valid X₃ h₃).2
  have h₁₂ : X₁ ≠ X₂ := fun h => distinct_upper.1 (congrArg coords h)
  have h₁₃ : X₁ ≠ X₃ := fun h => distinct_upper.2.1 (congrArg coords h)
  have h₂₃ : X₂ ≠ X₃ := fun h => distinct_upper.2.2 (congrArg coords h)
  rcases e₁ with a|a <;> rcases e₂ with b|b <;> rcases e₃ with c|c <;>
    first | exact h₁₂ (inj h₁ h₂ (a.trans b.symm)) |
            exact h₁₃ (inj h₁ h₃ (a.trans c.symm)) |
            exact h₂₃ (inj h₂ h₃ (b.trans c.symm))

#print axioms registered_iff
#print axioms exact_five
#print axioms no_inward_matching

end MO515077.RegisteredHallNine
