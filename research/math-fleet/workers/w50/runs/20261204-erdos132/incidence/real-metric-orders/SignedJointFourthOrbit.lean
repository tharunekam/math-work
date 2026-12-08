import SignedJointFrequency

open Finset
open scoped Classical
namespace Erdos132.JointFourthOrbit
open JointValuationDigits JointValuationFrequency SignedKrullLevel SignedCanonical

variable {k : Type*} [Field k]

theorem four_values (i h : k) (root : i^2= -1) (four : h^4=1) :
    h=1 ∨ h= -1 ∨ h=i ∨ h= -i := by
  have factors : (h-1)*(h+1)*(h-i)*(h+i)=0 := by
    linear_combination four-(h^2-1)*root
  rcases mul_eq_zero.mp factors with three|last
  · rcases mul_eq_zero.mp three with two|third
    · rcases mul_eq_zero.mp two with first|second
      · exact .inl (sub_eq_zero.mp first)
      · right; left; linear_combination second
    · exact .inr (.inr (.inl (sub_eq_zero.mp third)))
  · right; right; right; linear_combination last

theorem field_mem (F : Subfield k) (i h : k) (old : i∈F) (root : i^2= -1)
    (four : h^4=1) : h∈F := by
  rcases four_values i h root four with h|h|h|h
  · rw [h]; exact F.one_mem
  · rw [h]; exact F.neg_mem F.one_mem
  · rw [h]; exact old
  · rw [h]; exact F.neg_mem old

def turn (i : k) (p : k×k) : k×k := (i*p.1,-i*p.2)

noncomputable def orbit (i : k) (p : k×k) : Finset (k×k) := {p,-p,turn i p,-turn i p}

theorem action_mem (i h : k) (p : k×k) (root : i^2= -1) (four : h^4=1) :
    (h*p.1,h⁻¹*p.2)∈orbit i p := by
  classical
  have nz : i≠0 := by intro zero; rw [zero,zero_pow (by decide)] at root; exact zero_ne_one (by linear_combination -root)
  have inverse : i⁻¹= -i := by
    symm
    rw [←one_div]
    apply (eq_div_iff nz).mpr
    linear_combination -root
  rcases p with ⟨x,y⟩
  rcases four_values i h root four with pos|neg|ip|im
  · simp [pos,orbit]
  · simp [neg,orbit]
  · simp [ip,orbit,turn,inverse]
  · simp [im,orbit,turn,inverse]

variable {G : Type*} [LinearOrderedCommGroupWithZero G]
variable (v : Valuation ℂ G)

/-- All sites realizing one actual physical length have the same orbit of
paired displacement residues, including the horizontal diameter exception. -/
theorem equal_orbit (i : Residue v) (root : i^2= -1) (e u w : ℂ) (ne : e≠0) (nw : w≠0)
    (same : ‖u‖=‖w‖) (unit : v (u/w)=1) (four : (phase v (u/w) unit)^4=1)
    (hw : Fits v e w) :
    ∃hu : Fits v e u,digits v e ne u hu∈orbit i (digits v e ne w hw) := by
  obtain ⟨hu,h⟩ := equal_displacements v e u w ne nw same unit hw
  refine ⟨hu,?_⟩
  rw [h]
  exact action_mem i _ _ root four

/-- Once the selected residue subfield contains one square root of minus
one, belonging to it is automatic for every fourth-root phase. -/
theorem local_phases (F : Subfield (Residue v)) (i : Residue v) (inside : i∈F)
    (root : i^2= -1) (S : Finset ℂ)
    (four : ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→dist x y=dist a b→
      ∃unit:v ((y-x)/(b-a))=1,(phase v ((y-x)/(b-a)) unit)^4=1) : LocalPhases v F S := by
  intro a ma b mb ab x mx y my xy eq
  obtain ⟨unit,h⟩ := four a ma b mb ab x mx y my xy eq
  exact ⟨unit,field_mem F i _ inside root h⟩

end Erdos132.JointFourthOrbit
#print axioms Erdos132.JointFourthOrbit.four_values
#print axioms Erdos132.JointFourthOrbit.action_mem
#print axioms Erdos132.JointFourthOrbit.equal_orbit
#print axioms Erdos132.JointFourthOrbit.local_phases
