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

end Erdos132.EisensteinNormalSectors

#print axioms Erdos132.EisensteinNormalSectors.exhausts
