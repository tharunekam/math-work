import RamseyAllWidthFaces
import RamseyTraceRatio

namespace Erdos77Traces

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem common_pin_cap (k r : ℕ) (v : V) (I : Finset V)
    (inside : I⊆G.neighborFinset v) (clique : G.IsClique (I : Set V))
    (maximal : ∀ J⊆G.neighborFinset v,G.IsClique (J : Set V) → J.card≤I.card)
    (blue : Gᶜ.CliqueFree (k+1)) :
    ∀ J∈I.powersetCard r,(((G.neighborFinset v)\I).filter
      (fun x => J⊆I.filter (fun i => G.Adj i x))).card≤classicalRamsey (I.card-r+1) (k+1)-1 := by
  classical
  let X := G.neighborFinset v\I
  let present := fun x => I.filter (fun i => G.Adj i x)
  intro J hJ
  have data := Finset.mem_powersetCard.mp hJ
  have count := face_bound G (G.neighborFinset v) I (I\J) k inside clique maximal Finset.sdiff_subset blue
  rw [Finset.card_sdiff_of_subset data.1,data.2] at count
  have admitFace : X.filter (fun x => J⊆present x) ⊆ face G (G.neighborFinset v) I (I\J) := by
    intro x hx
    have mem := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨mem.1,?_⟩
    intro i hi
    have outer := Finset.mem_sdiff.mp hi
    have j : i∈J := by
      by_contra bad
      exact outer.2 (Finset.mem_sdiff.mpr ⟨outer.1,bad⟩)
    exact (Finset.mem_filter.mp (mem.2 j)).2
  have bound := Finset.card_le_card admitFace
  omega

/-- Every factorial moment of the whole neighborhood outside a maximum
clique is restricted by an actual off-diagonal Ramsey number. -/
theorem all_width_ramsey_face (k d r : ℕ) (v : V) (I : Finset V)
    (inside : I⊆G.neighborFinset v) (clique : G.IsClique (I : Set V))
    (maximal : ∀ J⊆G.neighborFinset v,G.IsClique (J : Set V) → J.card≤I.card)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (budget : ((G.neighborFinset v)\I).card*d+I.card*(diagonalRamsey k-1)≤
      I.card*((G.neighborFinset v)\I).card) :
    ((G.neighborFinset v)\I).card*d.choose r ≤
      I.card.choose r*(classicalRamsey (I.card-r+1) (k+1)-1) := by
  classical
  let X := G.neighborFinset v\I
  let present := fun x => I.filter (fun i => G.Adj i x)
  have sub (x : V) (_ : x∈X) : present x⊆I := Finset.filter_subset ..
  have cols (i : V) (hi : i∈I) : (X.filter (fun x => i∉present x)).card≤diagonalRamsey k-1 := by
    simpa only [X,present,Finset.mem_filter,hi,true_and] using opposite_cap G k v i I hi red blue
  have mean := Erdos77TraceConvex.mean_from_columns I X present sub (diagonalRamsey k-1) d cols budget
  exact Erdos77TraceConvex.all_widths I X present sub d r _ mean
    (common_pin_cap G k r v I inside clique maximal blue)

/-- Exact finite upper certificate for a neighborhood outside a largest
clique, using the two genuine Ramsey capacities and every trace width. -/
theorem affine_ramsey_population (k d s : ℕ) (v : V) (I : Finset V) (dm : d≤I.card)
    (inside : I⊆G.neighborFinset v) (clique : G.IsClique (I : Set V))
    (maximal : ∀ J⊆G.neighborFinset v,G.IsClique (J : Set V) → J.card≤I.card)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    ((G.neighborFinset v)\I).card*(d.choose (s+1)+(I.card-d)*d.choose s) ≤
      I.card.choose (s+1)*(classicalRamsey (I.card-(s+1)+1) (k+1)-1) +
      (I.card*(diagonalRamsey k-1))*d.choose s := by
  classical
  apply Erdos77TraceConvex.affine_population I ((G.neighborFinset v)\I)
    (fun x => I.filter (fun i => G.Adj i x)) (fun _ _ => Finset.filter_subset ..)
    (diagonalRamsey k-1) d s _ dm
  · intro i hi
    simpa only [Finset.mem_filter,hi,true_and] using opposite_cap G k v i I hi red blue
  · exact common_pin_cap G k (s+1) v I inside clique maximal blue

/-- In particular an outside population of at least twice the previous
diagonal order satisfies the central-width restrictions at every layer,
even when none of its individual traces has middle width. -/
theorem all_width_double_threshold (k t r : ℕ) (v : V) (I : Finset V)
    (inside : I⊆G.neighborFinset v) (half : I.card=2*t) (clique : G.IsClique (I : Set V))
    (maximal : ∀ J⊆G.neighborFinset v,G.IsClique (J : Set V) → J.card≤I.card)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (large : 2*(diagonalRamsey k-1)≤((G.neighborFinset v)\I).card) :
    ((G.neighborFinset v)\I).card*t.choose r ≤
      (2*t).choose r*(classicalRamsey (2*t-r+1) (k+1)-1) := by
  let N := ((G.neighborFinset v)\I).card
  let D := diagonalRamsey k-1
  have scaled := Nat.mul_le_mul_left t large
  have budget : N*t+I.card*D≤I.card*N := by
    rw [half]
    change t*(2*D)≤t*N at scaled
    calc
      _ = t*N+t*(2*D) := by ac_rfl
      _ ≤ t*N+t*N := Nat.add_le_add_left scaled _
      _ = _ := by rw [Nat.two_mul,Nat.add_mul]
  simpa only [half] using all_width_ramsey_face G k t r v I inside clique maximal red blue budget

end Erdos77Traces

#print axioms Erdos77Traces.all_width_ramsey_face
#print axioms Erdos77Traces.all_width_double_threshold

#print axioms Erdos77Traces.affine_ramsey_population
