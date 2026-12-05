import EisensteinSectorCertificate

namespace Erdos132.EisensteinNormalSectors

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open Erdos132.EisensteinExtremalWords Erdos132.EisensteinTipExtrema
open Erdos132.EisensteinSectorCertificate

def signature (p : Site) : List Bool :=
  [decide (0<2*p.1-p.2),decide (0<p.1-p.2),decide (0<p.1-2*p.2),
   decide (0< -p.2),decide (0< -p.1-p.2),decide (0< -p.1)]

def regular (p : Site) : Prop :=
  2*p.1-p.2≠0 ∧ p.1-p.2≠0 ∧ p.1-2*p.2≠0 ∧ p.2≠0 ∧ p.1+p.2≠0 ∧ p.1≠0

/-- An integral perturbation avoiding all six walls. -/
def perturb (p : Site) : Site := plus (scaled 10 p) (4,1)

theorem perturb_regular (p : Site) : regular (perturb p) := by
  dsimp [regular,perturb,plus,scaled]
  omega

theorem six_steps (p : Site) : stretch 6 p=scaled (-27) p := by
  apply Prod.ext <;> dsimp [stretch,step,scaled] <;> omega

theorem stretch_add (i j : Nat) (p : Site) : stretch (i+j) p=stretch i (stretch j p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => exact ih (step p)

theorem stretch_scaled (j : Nat) (c : Int) (p : Site) :
    stretch j (scaled c p)=scaled c (stretch j p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    have comm : step (scaled c p)=scaled c (step p) := by
      apply Prod.ext <;> dsimp [step,scaled] <;> grind
    simp only [stretch,comm,ih]

theorem six_period (j : Nat) (p : Site) : stretch (j+6) p=scaled (-27) (stretch j p) := by
  rw [stretch_add,six_steps,stretch_scaled]

/-- The twelve specified integer normals represent every open sign sector of
the six Eisenstein directions. -/
theorem exhausts (p : Site) (hg : regular p) :
    ∃ i : Nat, i<12 ∧ signature p=signature (normal i) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hg
  by_cases x : 0<p.1
  · by_cases y : 0<p.2
    · by_cases a : 0<p.1-2*p.2
      · refine ⟨0,by decide,?_⟩
        rw [show signature (normal 0)=[true,true,true,false,false,false] by decide]
        simp [signature]
        omega
      · by_cases b : 0<p.1-p.2
        · refine ⟨11,by decide,?_⟩
          rw [show signature (normal 11)=[true,true,false,false,false,false] by decide]
          simp [signature]
          omega
        · by_cases c : 0<2*p.1-p.2
          · refine ⟨10,by decide,?_⟩
            rw [show signature (normal 10)=[true,false,false,false,false,false] by decide]
            simp [signature]
            omega
          · refine ⟨9,by decide,?_⟩
            rw [show signature (normal 9)=[false,false,false,false,false,false] by decide]
            simp [signature]
            omega
    · by_cases a : 0<p.1+p.2
      · refine ⟨1,by decide,?_⟩
        rw [show signature (normal 1)=[true,true,true,true,false,false] by decide]
        simp [signature]
        omega
      · refine ⟨2,by decide,?_⟩
        rw [show signature (normal 2)=[true,true,true,true,true,false] by decide]
        simp [signature]
        omega
  · by_cases y : 0<p.2
    · by_cases a : 0<p.1+p.2
      · refine ⟨8,by decide,?_⟩
        rw [show signature (normal 8)=[false,false,false,false,false,true] by decide]
        simp [signature]
        omega
      · refine ⟨7,by decide,?_⟩
        rw [show signature (normal 7)=[false,false,false,false,true,true] by decide]
        simp [signature]
        omega
    · by_cases a : 0<2*p.1-p.2
      · refine ⟨3,by decide,?_⟩
        rw [show signature (normal 3)=[true,true,true,true,true,true] by decide]
        simp [signature]
        omega
      · by_cases b : 0<p.1-p.2
        · refine ⟨4,by decide,?_⟩
          rw [show signature (normal 4)=[false,true,true,true,true,true] by decide]
          simp [signature]
          omega
        · by_cases c : 0<p.1-2*p.2
          · refine ⟨5,by decide,?_⟩
            rw [show signature (normal 5)=[false,false,true,true,true,true] by decide]
            simp [signature]
            omega
          · refine ⟨6,by decide,?_⟩
            rw [show signature (normal 6)=[false,false,false,true,true,true] by decide]
            simp [signature]
            omega

def form (j : Nat) (p : Site) : Int :=
  match j with
  | 0 => 2*p.1-p.2
  | 1 => p.1-p.2
  | 2 => p.1-2*p.2
  | 3 => -p.2
  | 4 => -p.1-p.2
  | _ => -p.1

def weight : Nat → Int
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 9
  | 4 => 9
  | _ => 27

def digitProjection (p : Site) (j : Nat) := polar p (stretch j (1,0))

private theorem six_cases {j : Nat} (h : j<6) :
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega

theorem projection_form (p : Site) (j : Nat) (hj : j<6) :
    digitProjection p j=weight j * form j p := by
  rcases six_cases hj with h|h|h|h|h|h <;> subst j <;>
    simp [digitProjection,form,weight,stretch,step,polar] <;> omega

theorem projection_period (p : Site) (j : Nat) :
    digitProjection p (j+6)=(-27)*digitProjection p j := by
  unfold digitProjection
  rw [six_period]
  dsimp [scaled,polar]
  grind

private theorem signature_get (p : Site) (j : Nat) (hj : j<6) :
    (signature p).getD j false=decide (0<form j p) := by
  rcases six_cases hj with h|h|h|h|h|h <;> subst j <;> rfl

theorem signature_at (p q : Site) (eq : signature p=signature q) (j : Nat) (hj : j<6) :
    0<form j p ↔ 0<form j q := by
  have bits := congrArg (fun l : List Bool => l.getD j false) eq
  change (signature p).getD j false=(signature q).getD j false at bits
  rw [signature_get p j hj,signature_get q j hj] at bits
  constructor
  · intro h
    exact of_decide_eq_true (bits.symm.trans (decide_eq_true h))
  · intro h
    exact of_decide_eq_true (bits.trans (decide_eq_true h))

private theorem regular_nonzero (p : Site) (hg : regular p) (j : Nat) (hj : j<6) :
    form j p ≠ 0 := by
  obtain ⟨a,b,c,d,e,f⟩ := hg
  rcases six_cases hj with h|h|h|h|h|h <;> subst j <;> simp [form] <;> omega

theorem agrees_with_regular_perturb (p : Site) (j : Nat) (hj : j<6) (ne : form j p≠0) :
    0<form j p ↔ 0<form j (perturb p) := by
  rcases six_cases hj with h|h|h|h|h|h <;> subst j <;>
    simp [form,perturb,plus,scaled] at ne ⊢ <;> omega

theorem positive_weight (j : Nat) (hj : j<6) : 0<weight j := by
  rcases six_cases hj with h|h|h|h|h|h <;> subst j <;> decide

theorem digit_nonzero_of_regular (p : Site) (hg : regular p) (j : Nat) : digitProjection p j≠0 := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j<6
    · rw [projection_form p j small]
      have a := positive_weight j small
      have b := regular_nonzero p hg j small
      intro h
      rcases Int.mul_eq_zero.mp h with h|h <;> omega
    · have eq : j=(j-6)+6 := by omega
      have previous := ih (j-6) (by omega)
      rw [eq,projection_period]
      omega

theorem projection_agrees (p q : Site) (hp : regular p) (hq : regular q)
    (eq : signature p=signature q) (j : Nat) :
    0<digitProjection p j ↔ 0<digitProjection q j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j<6
    · rw [projection_form p j small,projection_form q j small]
      have signs := signature_at p q eq j small
      rcases six_cases small with h|h|h|h|h|h <;> subst j <;> simp [weight] <;> omega
    · have jj : j=(j-6)+6 := by omega
      have old := ih (j-6) (by omega)
      have pz := digit_nonzero_of_regular p hp (j-6)
      have qz := digit_nonzero_of_regular q hq (j-6)
      rw [jj,projection_period,projection_period]
      omega

instance (p : Site) : Decidable (regular p) := by
  unfold regular
  infer_instance

theorem normals_regular (i : Nat) (hi : i<12) : regular (normal i) := by
  have all : (List.range 12).all (fun j => decide (regular (normal j)))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp all) i (List.mem_range.mpr hi))

theorem strict_sign_preserved (p : Site) (j : Nat) (ne : digitProjection p j≠0) :
    0<digitProjection p j ↔ 0<digitProjection (perturb p) j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases small : j<6
    · have nz : form j p≠0 := by
        intro eq
        apply ne
        simp [projection_form p j small,eq]
      have signs := agrees_with_regular_perturb p j small nz
      rw [projection_form p j small,projection_form (perturb p) j small]
      rcases six_cases small with h|h|h|h|h|h <;> subst j <;> simp [weight] <;> omega
    · have jj : j=(j-6)+6 := by omega
      have old_ne : digitProjection p (j-6)≠0 := by
        intro z
        apply ne
        rw [jj,projection_period,z]
        rfl
      have old := ih (j-6) (by omega) old_ne
      have regularized := digit_nonzero_of_regular (perturb p) (perturb_regular p) (j-6)
      rw [jj,projection_period,projection_period]
      omega

/-- A single explicit sector normal preserves every nonzero digit projection,
even when the original normal is on one of the six walls. -/
theorem representative (p : Site) :
    ∃ i : Nat, i<12 ∧ ∀ j : Nat, digitProjection p j≠0 →
      (0<digitProjection p j ↔ 0<digitProjection (normal i) j) := by
  obtain ⟨i,hi,sg⟩ := exhausts (perturb p) (perturb_regular p)
  refine ⟨i,hi,?_⟩
  intro j nz
  exact (strict_sign_preserved p j nz).trans
    (projection_agrees _ _ (perturb_regular p) (normals_regular i hi) sg j)

end Erdos132.EisensteinNormalSectors

#print axioms Erdos132.EisensteinNormalSectors.exhausts
#print axioms Erdos132.EisensteinNormalSectors.projection_agrees
#print axioms Erdos132.EisensteinNormalSectors.representative
