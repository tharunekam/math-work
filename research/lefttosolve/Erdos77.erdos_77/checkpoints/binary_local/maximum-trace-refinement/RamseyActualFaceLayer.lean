import RamseyWeightedTraceGraph

namespace Erdos77Traces

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Count traces on one exact face size and keep the actual off-diagonal
Ramsey number. Every low trace occurs in at least the indicated number
of faces of size j. -/
theorem actual_face_layer (S I : Finset V) (k t j : ℕ) (width : t≤j) (layer : j≤I.card)
    (hI : I⊆S) (red : G.IsClique (I : Set V))
    (maximal : ∀ J⊆S,G.IsClique (J : Set V) → J.card≤I.card)
    (blue : Gᶜ.CliqueFree (k+1)) :
    ((S \ I).filter (fun x => (missingTrace G I x).card≤t)).card * (I.card-t).choose (j-t) ≤
      I.card.choose j * (classicalRamsey (j+1) (k+1)-1) := by
  classical
  let X := (S \ I).filter (fun x => (missingTrace G I x).card≤t)
  let faces := I.powersetCard j
  have lo (x : V) (hx : x∈X) :
      (I.card-t).choose (j-t)≤(faces.filter (fun T => missingTrace G I x⊆T)).card := by
    let J := missingTrace G I x
    have small : J.card≤t := (Finset.mem_filter.mp hx).2
    have sub : J⊆I := Finset.filter_subset .. 
    change (I.card-t).choose (j-t)≤((I.powersetCard j).filter (J⊆·)).card
    rw [Finset.card_filter_powersetCard_subset J I j sub (by omega)]
    have left := Nat.choose_symm (show I.card-j≤I.card-t by omega)
    have right := Nat.choose_symm (show I.card-j≤I.card-J.card by omega)
    rw [show I.card-t-(I.card-j)=j-t by omega] at left
    rw [show I.card-J.card-(I.card-j)=j-J.card by omega] at right
    rw [left,right]
    exact Nat.choose_le_choose _ (by omega)
  have hi (T : Finset V) (hT : T∈faces) :
      (X.filter (fun x => missingTrace G I x⊆T)).card≤classicalRamsey (j+1) (k+1)-1 := by
    have data := Finset.mem_powersetCard.mp hT
    have cap := face_bound G S I T k hI red maximal data.1 blue
    rw [data.2] at cap
    have inclusion : X.filter (fun x => missingTrace G I x⊆T) ⊆ face G S I T := by
      rw [face_eq_trace_filter]
      intro x hx
      have result := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp result.1).1,result.2⟩
    have count := Finset.card_le_card inclusion
    omega
  have count := Finset.card_nsmul_le_card_nsmul (r := fun x : V => fun T : Finset V => missingTrace G I x⊆T)
    (s := X) (t := faces) (m := (I.card-t).choose (j-t)) (n := classicalRamsey (j+1) (k+1)-1) lo hi
  simpa only [X,faces,Finset.card_powersetCard,nsmul_eq_mul,Nat.cast_id] using count

end Erdos77Traces

#print axioms Erdos77Traces.actual_face_layer
