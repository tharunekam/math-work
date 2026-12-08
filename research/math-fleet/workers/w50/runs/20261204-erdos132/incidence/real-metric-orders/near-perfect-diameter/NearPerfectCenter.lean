import NearPerfectBudget
import SaturatedStarPhysical

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)

theorem diameter_end_radii {x y O : Plane} {D : ℝ} (opposite : y=O+O-x) (d : dist x y=D) :
    dist x O=D/2 ∧ dist y O=D/2 := by
  have difference : x-y=(2:ℝ)•(x-O) := by rw [opposite,two_smul]; abel
  have flip : y-O= -(x-O) := by rw [opposite]; abel
  have double : dist x y = 2*dist x O := calc
    _ = ‖x-y‖ := dist_eq_norm _ _
    _ = ‖(2:ℝ)•(x-O)‖ := by rw [difference]
    _ = _ := by rw [norm_smul,dist_eq_norm]; norm_num
  have same : dist y O = dist x O := by rw [dist_eq_norm,flip,norm_neg,dist_eq_norm]
  constructor <;> linarith only [d,double,same]

/-- Index the residual matching by deleting a selected pair, retaining its
original pair labels and the induced map on physical endpoints. -/
theorem residual_matching {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (i : Fin m) :
    ∃ pick : Fin (m-1) → Fin m, ∃ u : (Fin (m-1) × Bool) ↪ Plane,
      (∀j,pick j≠i) ∧ (∀j,j≠i → ∃k,pick k=j) ∧ ∀t,u t=a (pick t.1,t.2) := by
  classical
  let I := (Finset.univ : Finset (Fin m)).erase i
  have count : I.card=m-1 := by simp [I]
  let e := I.orderIsoOfFin count
  let pick (j : Fin (m-1)) : Fin m := (e j).1
  have rem (j : Fin (m-1)) : pick j ≠ i := (Finset.mem_erase.mp (e j).2).1
  let a' : (Fin (m-1) × Bool) ↪ Plane := ⟨fun t => a (pick t.1,t.2),by
    intro u v eq
    have uv := a.injective eq
    apply Prod.ext
    · apply e.injective
      exact Subtype.ext (congrArg Prod.fst uv)
    · exact congrArg Prod.snd uv⟩
  refine ⟨pick,a',rem,?_,fun _=>rfl⟩
  intro j ne
  have mem : j∈I := Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩
  obtain ⟨k,hk⟩ := e.surjective ⟨j,mem⟩
  exact ⟨k,congrArg Subtype.val hk⟩

/-- If every matched pair has the same sum of endpoints, this sum is twice
a common physical circumcenter of the matched sites. -/
theorem common_circle_of_pair_sums {m : ℕ} (a : (Fin m × Bool) ↪ Plane) (D : ℝ)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D) (v : Plane)
    (same : ∀i,a (i,false)+a (i,true)=v) : ∃O : Plane,∀x∈ends a,dist x O=D/2 := by
  classical
  let O := (1/2:ℝ)•(v)
  have twice : O+O=v := by
    change (1/2:ℝ)•(v)+(1/2:ℝ)•(v)=v
    rw [← add_smul] <;> norm_num
  refine ⟨O,?_⟩
  intro x hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  have opp : a (j,true)=O+O-a (j,false) := by rw [twice,← same j]; abel
  have h := diameter_end_radii (O := O) opp (pairs j)
  cases b
  · exact h.1
  · exact h.2

/-- A diameter pair with at most m−1 actual spoke lengths to other matched
pairs forces every matched diameter to share its midpoint. -/
theorem common_circle_of_local_palette {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (i : Fin m) (B : Finset ℝ) (size : B.card≤m-1)
    (palette : ∀ b (t : Fin m × Bool), t.1≠i → dist (a t) (a (i,b))∈B) :
    ∃ O : Plane, ∀ x∈ends a, dist x O=D/2 := by
  classical
  let P := a (i,false)
  let Q := a (i,true)
  obtain ⟨pick,a',rem,onto,endpoint⟩ := residual_matching a i
  have distinct : P≠Q := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have avoid (t : Fin (m-1) × Bool) (b : Bool) : a' t ≠ a (i,b) :=
    fun eq => rem t.1 (congrArg Prod.fst (a.injective ((endpoint t).symm.trans eq)))
  have allowed (t : Fin (m-1) × Bool) (b : Bool) : dist (a' t) (a (i,b))∈B :=
    (endpoint t).symm ▸ palette b (pick t.1,t.2) (rem t.1)
  have result := Erdos132.SaturatedDiameterStar.physical S P Q (inside _) (inside _) distinct
    (fun p hp q hq => (upper p hp q hq).trans_eq (pairs i).symm) a' (fun t => (endpoint t).symm ▸ inside _)
    (fun t => ⟨avoid t false,avoid t true⟩) (fun j => by rw [endpoint,endpoint]; exact (pairs (pick j)).trans (pairs i).symm)
    B size (fun t => ⟨allowed t false,allowed t true⟩)
  have every (j : Fin m) : a (j,true) = P+Q-a (j,false) := by
    by_cases eq : j=i
    · subst j
      change Q=P+Q-P
      abel
    · obtain ⟨k,why⟩ := onto j eq
      have h := result k
      simpa only [endpoint,why] using h
  apply common_circle_of_pair_sums a D pairs (P+Q)
  intro j
  rw [every j]
  abel

/-- A clean matching pair uses the whole non-diameter palette on its remaining spokes.
    The physically saturated star supplies one common circle for every matched endpoint. -/
theorem common_circle {S : Finset Plane} {m : ℕ} (D : ℝ)
    (a : (Fin m × Bool) ↪ Plane) (inside : ∀ t, a t∈S)
    (pairs : ∀ i, dist (a (i,false)) (a (i,true))=D)
    (upper : ∀ p∈S, ∀ q∈S, dist p q≤D)
    (size : ((spectrum S).erase D).card=m-1)
    (i : Fin m) (clean : ∀ b (t : Fin m × Bool), t.1≠i → dist (a (i,b)) (a t) ≠ D) :
    ∃ O : Plane, ∀ x∈ends a, dist x O=D/2 := by
  classical
  apply common_circle_of_local_palette D a inside pairs upper i ((spectrum S).erase D) size.le
  intro b t other
  have different : a t≠a (i,b) := fun eq => other (congrArg Prod.fst (a.injective eq))
  exact Finset.mem_erase.mpr ⟨fun eq => clean b t other ((dist_comm _ _).trans eq),
    Finset.mem_image.mpr ⟨(a t,a (i,b)),Finset.mem_offDiag.mpr ⟨inside _,inside _,different⟩,rfl⟩⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.common_circle_of_pair_sums
#print axioms Erdos132.NearPerfectMatching.residual_matching
#print axioms Erdos132.NearPerfectMatching.diameter_end_radii
#print axioms Erdos132.NearPerfectMatching.common_circle_of_local_palette
#print axioms Erdos132.NearPerfectMatching.common_circle
