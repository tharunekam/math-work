import PositiveForeignPowers
import TotallyPositiveSample

namespace Erdos132.ForeignRatioClassification
open Erdos132.PlanarGram Finset
open scoped Classical

/-- A genuine two-class planar realization: a positive frozen distance and
a positive marked distance both occur. The labels in M are ordinary lengths
and x is a multiplier of squared lengths. -/
def Admits (K : Subfield ℝ) (x : ℝ) (n : ℕ) : Prop :=
  ∃(A : Finset Plane) (M : Finset ℝ),A.card=n ∧ (0:ℝ)∉M ∧
    (∃e∈A.offDiag,dist e.1 e.2∉M) ∧ (∃e∈A.offDiag,dist e.1 e.2∈M) ∧
    (∀e∈A.offDiag,dist e.1 e.2∉M→sqDist e.1 e.2∈K) ∧
    (∀e∈A.offDiag,dist e.1 e.2∈M→sqDist e.1 e.2/x∈K)

theorem realize {K : Subfield ℝ} {x : ℝ} (pos : 0<x) (out : x∉K)
    (W : TotallyPositiveRealization.Witness K x) (n : ℕ) (size : 3≤n) : Admits K x n := by
  classical
  let B : Finset K := (range (n-2)).image (fun t : ℕ => (t:K))
  have count : B.card=n-2 := by
    have inj : Function.Injective (fun t : ℕ => (t:K)) := Nat.cast_injective
    simpa [B,card_image_of_injective _ inj]
  let Q : Finset Plane := {W.left}
  obtain ⟨A,card,hA,qA,hit,edges⟩ := W.sample out B Q (by
    intro q hq
    exact Or.inl (mem_singleton.mp hq))
  have sameSize : A.card=n := by
    rw [count] at card
    have one : Q.card=1 := by simp [Q]
    omega
  have left : W.left∈A := qA (by simp [Q])
  have hl : sqDist W.hub W.left=x := hit W.left (by simp [Q])
  have sym (p q : Plane) : sqDist p q=sqDist q p := by simp only [sqDist,dist_comm p q]
  have equivalence (a b : Plane) (ha : a∈A) (hb : b∈A) : sqDist a b∉K ↔ sqDist a b=x := by
    constructor
    · intro no
      rcases (edges a ha b hb).mp no with ⟨rfl,t⟩|⟨rfl,t⟩
      · exact hit _ t
      · exact (sym _ _).trans (hit _ t)
    · intro eq
      exact eq.symm ▸ out
  have ordinary (p q : Plane) : dist p q=Real.sqrt x ↔ sqDist p q=x := by
    constructor
    · intro eq
      rw [sqDist,eq,Real.sq_sqrt pos.le]
    · intro eq
      simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt eq
  let M : Finset ℝ := {Real.sqrt x}
  have classify (a b : Plane) (ha : a∈A) (hb : b∈A) : dist a b∈M ↔ sqDist a b∉K :=
    (Finset.mem_singleton.trans (ordinary a b)).trans (equivalence a b ha hb).symm
  have tooFew : ({W.hub,W.left} : Finset Plane).card<A.card := by
    have bound : ({W.hub,W.left} : Finset Plane).card≤2 := card_le_two
    omega
  obtain ⟨u,ua,away⟩ := exists_mem_notMem_of_card_lt_card tooFew
  have uh : u≠W.hub := fun eq => away (by simp [eq])
  have ul : u≠W.left := fun eq => away (by simp [eq])
  have base : sqDist u W.hub∈K := by
    by_contra ne
    rcases (edges u ua W.hub hA).mp ne with ⟨eq,_⟩|⟨_,inQ⟩
    · exact uh eq
    · exact ul (mem_singleton.mp inQ)
  refine ⟨A,M,sameSize,?_,?_,?_,?_,?_⟩
  · exact fun yes => (Real.sqrt_pos.mpr pos).ne (mem_singleton.mp yes)
  · exact ⟨(u,W.hub),mem_offDiag.mpr ⟨ua,hA,uh⟩,fun yes => (classify u W.hub ua hA).mp yes base⟩
  · exact ⟨(W.hub,W.left),mem_offDiag.mpr ⟨hA,left,W.disjoint.1⟩,mem_singleton.mpr ((ordinary _ _).mpr hl)⟩
  · intro e he no
    obtain ⟨a,b,_⟩ := mem_offDiag.mp he
    exact Classical.byContradiction (fun notin => no ((classify _ _ a b).mpr notin))
  · intro e _ yes
    have sq := (ordinary e.1 e.2).mp (mem_singleton.mp yes)
    rw [sq,div_self pos.ne']
    exact K.one_mem

/-- Necessary and sufficient over the given real embedding of K. Every
admissible generator has a second, different positive K-conjugate. -/
theorem iff_quadratic (K : Subfield ℝ) (x : ℝ) (pos : 0<x) (out : x∉K) (n : ℕ) (size : 6≤n) :
    Admits K x n ↔ ∃s t : K,0<(s:ℝ) ∧ 0<(t:ℝ) ∧ x^2-(s:ℝ)*x+(t:ℝ)=0 := by
  constructor
  · rintro ⟨A,M,card,zero,fixed,varies,ordinary,special⟩
    obtain ⟨s,t,sp,tp,root,_,_⟩ := (PositiveForeignPowers.physical A M K x
      (by omega) pos out zero fixed varies ordinary special).1
    exact ⟨s,t,sp,tp,root⟩
  · rintro ⟨s,t,sp,tp,root⟩
    obtain ⟨W⟩ := TotallyPositiveRealization.construct K x out s t sp tp root
    exact realize pos out W n (by omega)

end Erdos132.ForeignRatioClassification
#print axioms Erdos132.ForeignRatioClassification.realize
#print axioms Erdos132.ForeignRatioClassification.iff_quadratic
