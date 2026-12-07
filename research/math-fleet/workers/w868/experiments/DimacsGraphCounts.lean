import W868Draft.GraphCounterCounts
import W868Draft.DimacsPairs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Sym.Sym2

namespace W868.DimacsPairs

open SimpleGraph

variable {n : Nat} [NeZero n]

def edgePair (n : Nat) [NeZero n] (k : Nat) : Sym2 (Fin n) :=
  s(Fin.ofNat n (endpoints n k).1,Fin.ofNat n (endpoints n k).2)

noncomputable def edgeValue (G : SimpleGraph (Fin n)) (k : Nat) : Bool := by
  classical
  exact decide (edgePair n k ∈ G.edgeSet)

private theorem fin_round (x : Fin n) : Fin.ofNat n x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

private def indexOfPair : Sym2 (Fin n) → Nat :=
  Sym2.lift ⟨fun a b => edgeNumber n a.val b.val, fun a b => edgeNumber_comm n a.val b.val⟩

private theorem decoded_index (w : Supported n) {k : Nat} (hk : k ∈ allVariables n) :
    indexOfPair (edgePair n k) = k := by
  obtain ⟨lt,hi,idx⟩ := from_index w hk
  change edgeNumber n ((endpoints n k).1 % n) ((endpoints n k).2 % n) = k
  rw [Nat.mod_eq_of_lt (lt.trans hi),Nat.mod_eq_of_lt hi,idx]

private theorem decoded_pair (w : Supported n) (x y : Fin n) (ne : x ≠ y) :
    edgeNumber n x.val y.val ∈ allVariables n ∧
      edgePair n (edgeNumber n x.val y.val) = s(x,y) := by
  have forward (a b : Fin n) (ab : a < b) :
      edgeNumber n a.val b.val ∈ allVariables n ∧
        edgePair n (edgeNumber n a.val b.val) = s(a,b) := by
    obtain ⟨inside,e⟩ := from_pair w ab b.isLt
    exact ⟨inside,by simp only [edgePair,e,fin_round]⟩
  by_cases lt : x < y
  · exact forward x y lt
  · obtain ⟨inside,pair⟩ := forward y x (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
    rw [edgeNumber_comm n x.val y.val]
    exact ⟨inside,pair.trans Sym2.eq_swap⟩

theorem edge_count_exact (w : Supported n) (G : SimpleGraph (Fin n)) :
    (allVariables n).countP (edgeValue G) = Nat.card G.edgeSet := by
  classical
  apply GraphCounter.edge_count G (allVariables n) (edgeValue G) (edgePair n) List.nodup_range
  · intro i hi j hj eq
    exact (decoded_index w hi).symm.trans ((congrArg indexOfPair eq).trans (decoded_index w hj))
  · apply Sym2.ind
    intro a b ne
    have pair := decoded_pair w a b (fun h => ne (Sym2.mk_isDiag_iff.mpr h))
    exact ⟨_,pair⟩
  · intro i _
    simp [edgeValue]

/-- In the encoder an incident row is ordered by the opposite endpoint.
There are no duplicate variables, even where this differs from edge-ID order. -/
theorem degree_count_exact (w : Supported n) (G : SimpleGraph (Fin n)) (x : Fin n) :
    (neighborVariables n x.val).countP (edgeValue G) = Nat.card (G.neighborSet x) := by
  classical
  let ys := (List.range n).filter fun y => y != x.val
  let var := edgeNumber n x.val
  let dest (k : Nat) := Fin.ofNat n (other n x.val k)
  have membership {y : Nat} : y ∈ ys ↔ y < n ∧ y ≠ x.val := by simp [ys]
  have recover (y : Nat) (hy : y ∈ ys) : (dest (var y)).val = y := by
    obtain ⟨bound,diff⟩ := membership.mp hy
    have rev := (incident_roundtrip w x.isLt bound diff.symm).2
    change other n x.val (edgeNumber n x.val y) % n = y
    rw [rev,Nat.mod_eq_of_lt bound]
  have distinct : (ys.map var).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro a ha b hb e
    exact (recover a ha).symm.trans ((congrArg (fun k => (dest k).val) e).trans (recover b hb))
  apply GraphCounter.degree_count G x (ys.map var) (edgeValue G) dest distinct
  · intro i hi j hj eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    exact congrArg var ((recover a ha).symm.trans ((congrArg Fin.val eq).trans (recover b hb)))
  · intro y ne
    have diff : y.val ≠ x.val := fun h => ne (Fin.ext h.symm)
    have hy := membership.mpr ⟨y.isLt,diff⟩
    exact ⟨var y.val,List.mem_map.mpr ⟨y.val,hy,rfl⟩,Fin.ext (recover y.val hy)⟩
  · intro k hk
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hk
    obtain ⟨bound,diff⟩ := membership.mp hy
    let v : Fin n := ⟨y,bound⟩
    have ne : x ≠ v := fun h => diff (congrArg Fin.val h).symm
    have e : edgePair n (var y) = s(x,v) := (decoded_pair w x v ne).2
    have atV : dest (var y) = v := Fin.ext (recover y hy)
    simp [edgeValue,e,atV]

end W868.DimacsPairs

#print axioms W868.DimacsPairs.edge_count_exact
#print axioms W868.DimacsPairs.degree_count_exact
