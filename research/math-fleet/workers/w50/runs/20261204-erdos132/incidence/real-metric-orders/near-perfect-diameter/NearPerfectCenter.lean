import NearPerfectBudget
import SaturatedStarPhysical

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)

private theorem circle_pair {x y O : Plane} {D : ℝ} (opposite : y=O+O-x) (d : dist x y=D) :
    dist x O=D/2 ∧ dist y O=D/2 := by
  have difference : x-y=(2:ℝ)•(x-O) := by rw [opposite,two_smul]; abel
  have flip : y-O= -(x-O) := by rw [opposite]; abel
  have double : dist x y = 2*dist x O := calc
    _ = ‖x-y‖ := dist_eq_norm _ _
    _ = ‖(2:ℝ)•(x-O)‖ := by rw [difference]
    _ = _ := by rw [norm_smul,dist_eq_norm]; norm_num
  have same : dist y O = dist x O := by rw [dist_eq_norm,flip,norm_neg,dist_eq_norm]
  constructor <;> linarith only [d,double,same]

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
  have distinct : P≠Q := fun eq => Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have avoid (t : Fin (m-1) × Bool) (b : Bool) : a' t ≠ a (i,b) :=
    fun eq => rem t.1 (congrArg Prod.fst (a.injective eq))
  have allowed (t : Fin (m-1) × Bool) (b : Bool) : dist (a' t) (a (i,b))∈B :=
    palette b (pick t.1,t.2) (rem t.1)
  have result := Erdos132.SaturatedDiameterStar.physical S P Q (inside _) (inside _) distinct
    (fun p hp q hq => (upper p hp q hq).trans_eq (pairs i).symm) a' (fun t => inside _)
    (fun t => ⟨avoid t false,avoid t true⟩) (fun j => (pairs (pick j)).trans (pairs i).symm)
    B size (fun t => ⟨allowed t false,allowed t true⟩)
  have every (j : Fin m) : a (j,true) = P+Q-a (j,false) := by
    by_cases eq : j=i
    · subst j
      change Q=P+Q-P
      abel
    · have jmem : j∈I := Finset.mem_erase.mpr ⟨eq,Finset.mem_univ _⟩
      obtain ⟨k,hk⟩ := e.surjective ⟨j,jmem⟩
      have why : pick k=j := congrArg Subtype.val hk
      have h := result k
      change a (pick k,true) = P+Q-a (pick k,false) at h
      simpa only [why] using h
  let O := (1/2:ℝ)•(P+Q)
  have twice : O+O=P+Q := by
    change (1/2:ℝ)•(P+Q)+(1/2:ℝ)•(P+Q)=P+Q
    rw [← add_smul] <;> norm_num
  refine ⟨O,?_⟩
  intro x hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  have h := circle_pair (O := O) ((every j).trans (by rw [twice])) (pairs j)
  cases b
  · exact h.1
  · exact h.2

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
#print axioms Erdos132.NearPerfectMatching.common_circle_of_local_palette
#print axioms Erdos132.NearPerfectMatching.common_circle
