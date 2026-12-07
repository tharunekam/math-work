import CircleSharpDefect

namespace Erdos132.OptionalCircleStability
open Finset CircleRootEnclosure
open CircleIncidence (Plane)
open RegularRingCoordinates (chart)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical Pointwise

/-- A set on one circle, together with its optional center, can lose at
most one old distance label. This estimate uses the actual ambient counts. -/
theorem old_palette {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (cover : ∀x∈A,x=o ∨ dist o x=r) :
    (spectrum (A.erase o)).card≤(rareDistances A).card+1 := by
  classical
  let B := A.erase o
  have circle (y : Plane) (hy : y∈B) : dist o y=r :=
    (cover y (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1
  by_cases has : o∈A
  · have sub := CircleSharpDefect.original_rare circle
    have eq : insert o B=A := insert_erase has
    rw [eq] at sub
    have count := card_le_card sub
    by_cases used : r∈spectrum B
    · rw [card_erase_of_mem used] at count
      change (spectrum B).card≤(rareDistances A).card+1
      omega
    · rw [erase_eq_of_notMem used] at count
      exact count.trans (Nat.le_succ _)
  · have eq : B=A := erase_eq_of_notMem has
    have all : spectrum B⊆rareDistances B := by
      intro d hd
      exact mem_filter.mpr ⟨hd,CollinearRare.realized_pos hd,
        TwoRingGeometry.multiplicity_on_circle B o r d (fun y hy => (dist_comm y o).trans (circle y hy))⟩
    have count:=card_le_card all
    change (spectrum B).card≤(rareDistances A).card+1
    have rename : (rareDistances B).card=(rareDistances A).card := congrArg (fun S : Finset Plane => (rareDistances S).card) eq
    omega

/-- Fewer than three quarters of the site count in rare labels, with
explicit finite endpoint, forces a regular polygon containing the original
noncentral sites and realizing exactly their Euclidean distance spectrum. -/
theorem from_budget {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (cover : ∀x∈A,x=o ∨ dist o x=r)
    (budget : 4*(rareDistances A).card+6<3*(A.card-1)) :
    ∃t : ℕ, ∃ht : 0<t, A.card-1≤t ∧ t≤2*(rareDistances A).card+3 ∧
      ∃a : ℂ, ∃ha : a≠0, ‖a‖=r ∧
        A.erase o⊆polygonOf t ht (chart.symm o) a ha ∧
        spectrum (A.erase o)=spectrum (polygonOf t ht (chart.symm o) a ha) ∧
        ((polygonOf t ht (chart.symm o) a ha) \ A.erase o).card=t-(A.erase o).card := by
  classical
  let B := A.erase o
  let X := units B o
  let t := (X/X).card
  have circle (y : Plane) (hy : y∈B) : dist o y=r :=
    (cover y (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1
  have enough : A.card-1≤B.card := by
    by_cases has : o∈A
    · exact (card_erase_of_mem has).ge
    · change A.card-1≤(A.erase o).card
      rw [erase_eq_of_notMem has]
      omega
  have someB : B.Nonempty := card_pos.mp (by omega)
  have cap : t≤2*(spectrum B).card+1 := quotient_card hr circle
  have palette : (spectrum B).card≤(rareDistances A).card+1 := old_palette hr cover
  have xcard : X.card=B.card := units_card hr circle
  have small : 2*t<3*X.card := by omega
  obtain ⟨ht,a,ha,magnitude,subset,old⟩:=cover_with_full_spectrum hr circle someB small
  let P:=polygonOf t ht (chart.symm o) a ha
  have cardP : P.card=t := polygonOf_card t ht _ _ _
  have sub : B⊆P := subset
  have low:=card_le_card sub
  refine ⟨t,ht,by omega,by omega,a,ha,magnitude,sub,old,?_⟩
  change (P \ B).card=t-B.card
  rw [card_sdiff_of_subset sub,cardP]

/-- Uniform stability near the sharp half-order lower bound.
At most 2k+4 polygon vertices can be absent, even if the center is present. -/
theorem near_half {A : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (cover : ∀x∈A,x=o ∨ dist o x=r) (k : ℕ)
    (many : 4*k+9<A.card) (few : (rareDistances A).card≤A.card/2+k) :
    ∃t : ℕ, ∃ht : 0<t, A.card-1≤t ∧ t≤A.card+2*k+3 ∧
      ∃a : ℂ, ∃ha : a≠0, ‖a‖=r ∧ A.erase o⊆polygonOf t ht (chart.symm o) a ha ∧
        spectrum (A.erase o)=spectrum (polygonOf t ht (chart.symm o) a ha) ∧
        ((polygonOf t ht (chart.symm o) a ha) \ A.erase o).card≤2*k+4 := by
  obtain ⟨t,ht,lower,upper,a,ha,norm,sub,old,missing⟩:=from_budget hr cover (by omega)
  have size : A.card-1≤(A.erase o).card := by
    by_cases has : o∈A
    · exact (card_erase_of_mem has).ge
    · rw [erase_eq_of_notMem has];omega
  exact ⟨t,ht,lower,by omega,a,ha,norm,sub,old,by omega⟩

end Erdos132.OptionalCircleStability
#print axioms Erdos132.OptionalCircleStability.old_palette
#print axioms Erdos132.OptionalCircleStability.from_budget
#print axioms Erdos132.OptionalCircleStability.near_half
