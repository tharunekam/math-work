import TerminalPacking
import CommonRadiusDirections
import PinnedIncidences
import CollinearRare

namespace Erdos132.TerminalStarBudget
open Finset Erdos132.CollinearRare
open Erdos132.CommonRadiusDirections (wedge form)
open Erdos132.PinnedIncidences (neighbors deg edges)
open Erdos132.TerminalCircleCover (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A single center with three equal-length displacement vectors in different
unoriented directions. These four sites lock the physical Gram matrix. -/
def Star (A : Finset Plane) (d : ℝ) : Prop :=
  ∃ o ∈ A, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
    dist o a=d ∧ dist o b=d ∧ dist o c=d ∧
    wedge (o,a) (o,b)≠0 ∧ wedge (o,a) (o,c)≠0 ∧ wedge (o,b) (o,c)≠0

noncomputable def certified (A : Finset Plane) : Finset ℝ :=
  (spectrum A).filter (Star A)

private theorem big_degree (A : Finset Plane) (d : ℝ) (many : A.card<pairMultiplicity A d) :
    ∃ o ∈ A, 2<(neighbors A o d).card := by
  classical
  by_contra! small
  have h : 2*pairMultiplicity A d≤A.card*2 := calc
    _ = (edges A d).card := (PinnedIncidences.twice_multiplicity A d).symm
    _ = ∑ o ∈ A, deg A o d := (PinnedIncidences.column A d).symm
    _ ≤ ∑ _o ∈ A, 2 := sum_le_sum (fun o ho => small o ho)
    _ = _ := by simp
  omega

private theorem no_midpoint {A : Finset Plane} {o a b : Plane} {d : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (ne : a≠b) (da : dist o a=d)
    (missing : 2*d ∉ spectrum A) : o+o≠a+b := by
  intro midpoint
  have diff : a-b=(2:ℝ) • (a-o) := by
    rw [two_smul]
    calc
      a-b = (a-o)+(a-o)+((o+o)-(a+b)) := by abel
      _ = (a-o)+(a-o) := by rw [midpoint,sub_self,add_zero]
  have twice : dist a b=2*d := calc
    _ = ‖a-b‖ := dist_eq_norm _ _
    _ = ‖(2:ℝ) • (a-o)‖ := congrArg norm diff
    _ = 2*d := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← dist_eq_norm,dist_comm a o,da]
  exact missing (mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ne⟩,twice⟩)

theorem terminal_frequent {A : Finset Plane} {d : ℝ} (many : A.card<pairMultiplicity A d)
    (missing : 2*d ∉ spectrum A) : Star A d := by
  classical
  obtain ⟨o,ho,big⟩ := big_degree A d many
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp big
  have data (x : Plane) (hx : x ∈ neighbors A o d) : x ∈ A ∧ dist o x=d := by
    obtain ⟨h,length⟩ := mem_filter.mp hx
    exact ⟨(mem_erase.mp h).2,length⟩
  obtain ⟨aA,da⟩ := data a ha
  obtain ⟨bA,db⟩ := data b hb
  obtain ⟨cA,dc⟩ := data c hc
  have one := CommonRadiusDirections.transverse o a b ab (no_midpoint aA bA ab da missing) (da.trans db.symm)
  have two := CommonRadiusDirections.transverse o a c ac (no_midpoint aA cA ac da missing) (da.trans dc.symm)
  have three := CommonRadiusDirections.transverse o b c bc (no_midpoint bA cA bc db missing) (db.trans dc.symm)
  exact ⟨o,ho,a,aA,b,bA,c,cA,da,db,dc,one,two,three⟩

/-- Every certified radius actually furnishes four original sites forcing a
scalar Gram form from exactly two equal-length comparisons. -/
theorem certified_lock {A : Finset Plane} {d : ℝ} (hd : d ∈ certified A) :
    ∃ o ∈ A, ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      dist o x=d ∧ dist o y=d ∧ dist o z=d ∧
      ∀ a b c : ℝ, form a b c (o,y)=form a b c (o,x) →
        form a b c (o,z)=form a b c (o,x) → a=c ∧ b=0 := by
  obtain ⟨o,ho,x,hx,y,hy,z,hz,dx,dy,dz,uv,uw,vw⟩ := (mem_filter.mp hd).2
  refine ⟨o,ho,x,hx,y,hy,z,hz,dx,dy,dz,?_⟩
  exact CommonRadiusDirections.gram_lock (o,x) (o,y) (o,z) (dx.trans dy.symm) (dx.trans dz.symm) uv uw vw

theorem terminal_subset (A : Finset Plane) :
    TerminalAnnulus.terminals (spectrum A) ⊆ rareDistances A ∪ certified A := by
  classical
  intro d hd
  obtain ⟨realized,missing⟩ := mem_filter.mp hd
  by_cases small : pairMultiplicity A d≤A.card
  · exact mem_union_left _ (mem_filter.mpr ⟨realized,realized_pos realized,small⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨realized,terminal_frequent (lt_of_not_ge small) missing⟩)

/-- Unconditionally, a planar configuration has many rare lengths or many
different radii with a four-site common-center Gram certificate. -/
theorem cardinal (A : Finset Plane) :
    A.card≤8*((rareDistances A).card+(certified A).card+1)^2 := by
  have one := card_le_card (terminal_subset A)
  have two := card_union_le (rareDistances A) (certified A)
  have n : TerminalCircleCover.count A≤(rareDistances A).card+(certified A).card+1 := by
    unfold TerminalCircleCover.count
    omega
  exact (TerminalPacking.cardinal A).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left n 2))

/-- If no pinned radius has neighbors in three different unoriented
directions, the original rare-distance count grows at least as sqrt(n/8)−1. -/
theorem no_star (A : Finset Plane) (without : ∀ d : ℝ, ¬ Star A d) :
    A.card≤8*((rareDistances A).card+1)^2 := by
  classical
  have empty : certified A=∅ := eq_empty_iff_forall_notMem.mpr
    (fun d hd => without d (mem_filter.mp hd).2)
  simpa only [empty,card_empty,Nat.add_zero] using cardinal A

end Erdos132.TerminalStarBudget

#print axioms Erdos132.TerminalStarBudget.terminal_frequent
#print axioms Erdos132.TerminalStarBudget.certified_lock
#print axioms Erdos132.TerminalStarBudget.terminal_subset
#print axioms Erdos132.TerminalStarBudget.cardinal
#print axioms Erdos132.TerminalStarBudget.no_star
