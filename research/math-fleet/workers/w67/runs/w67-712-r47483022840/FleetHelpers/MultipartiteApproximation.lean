import FleetHelpers.FiniteMultipartiteError
import FleetHelpers.MultipartiteLimit

noncomputable section
namespace FleetHelpers.MultipartiteApproximation
open Finset Filter
open scoped Topology
open FleetHelpers.FiniteMultipartite (Face)
variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

/-- Only exceptional triples that actually occur in the family incur a cost. -/
theorem finite (H X : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (f : V→I) (c : I→B) (r : I→I→Prop)
    (asym : ∀ {i j},r i j→¬r j i) (inside : ∀ {i j},c i=c j→¬r i j)
    (across : ∀ {i j},c i≠c j→r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (represented : ∀ i j k,({i,j,k}:Finset V)∈H→Face c r (f i) (f j) (f k) ∨ {i,j,k}∈X) :
    54*H.card+9*(Fintype.card V)^2≤5*(Fintype.card V)^3+27*Fintype.card V+54*(H∩X).card := by
  classical
  have v := FiniteMultipartiteError.second_order (H \ X) (fun e h=>hu e (mem_sdiff.mp h).1)
    f c r asym inside across free (fun i j k h=>
      (represented i j k (mem_sdiff.mp h).1).resolve_right (mem_sdiff.mp h).2)
  have c0 := card_sdiff_add_card_inter H X
  omega

/-- Allow a different template and exception family at each order. If the
exceptional edge density tends to zero, representability still bounds
the ordinary limiting density by five ninths. -/
theorem limiting (H X : (n : ℕ)→Finset (Finset (Fin n))) (d : ℝ)
    (represented : ∀ᶠ n in atTop,(∀ e∈H n,e.card=3) ∧
      ∃ (c : Fin n→Fin n) (r : Fin n→Fin n→Prop),
        (∀ {i j},r i j → ¬r j i) ∧ (∀ {i j},c i=c j → ¬r i j) ∧
        (∀ {i j},c i≠c j → r i j ∨ r j i) ∧ MultipartiteOrder.SquareFree c r ∧
        ∀ i j k,({i,j,k}:Finset (Fin n))∈H n → Face c r i j k ∨ {i,j,k}∈X n)
    (hd : Tendsto (fun n=>((H n).card:ℝ)/n.choose 3) atTop (𝓝 d))
    (negligible : Tendsto (fun n=>((H n∩X n).card:ℝ)/n.choose 3) atTop (𝓝 0)) :
    d≤5/9 := by
  classical
  let good := fun n=>H n \ X n
  have accepted : ∀ᶠ n in atTop,54*(good n).card≤5*n^3 := by
    filter_upwards [represented] with n h
    obtain ⟨hu,c,r,asym,inside,across,free,sub⟩ := h
    have goodBound := FleetHelpers.FiniteMultipartite.edge_bound (good n) (fun e h=>hu e (mem_sdiff.mp h).1)
      id c r asym inside across free
      (fun i j k he=>(sub i j k (mem_sdiff.mp he).1).resolve_right (mem_sdiff.mp he).2)
    simpa only [Fintype.card_fin] using goodBound
  apply MultipartiteLimit.limiting (fun n=>(good n).card) d accepted
  have eq : (fun n=>((good n).card:ℝ)/n.choose 3)=
      (fun n=>((H n).card:ℝ)/n.choose 3-((H n∩X n).card:ℝ)/n.choose 3) := by
    funext n
    have card : ((good n).card:ℝ)+((H n∩X n).card:ℝ)=(H n).card := by
      exact_mod_cast card_sdiff_add_card_inter (H n) (X n)
    rw [← sub_div]
    congr 1
    linarith only [card]
  rw [eq]
  simpa only [sub_zero] using hd.sub negligible

#print axioms finite
#print axioms limiting
end FleetHelpers.MultipartiteApproximation
