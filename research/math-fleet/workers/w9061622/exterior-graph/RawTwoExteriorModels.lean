module

public import RawTwoExteriorClassification
import all CubicCycleBoundary

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

/-- The canonical host relation on four core slots followed by s exterior slots. -/
def modelEdge (s : Nat) (u v : Fin (4*1+s)) := CubicCycleBoundary.edge u.val v.val

private def ModelData (s : Nat) : Prop :=
  (∀ u v, modelEdge s u v=modelEdge s v u) ∧ (∀ u,modelEdge s u u=false) ∧
  HostCubic.SquareFree (fun u v => modelEdge s u v=true) ∧
  HostCubic.wholeLeave (fun u v => modelEdge s u v=true) (fun a : Fin 4 => Fin.castAdd s a) ∧
  (∀ a : Fin 4,finiteSum (fun v => (modelEdge s (Fin.castAdd s a) v).toNat)=3) ∧
  (∀ a : Fin 4,finiteSum (fun w : Fin s => (modelEdge s (Fin.castAdd s a) (Fin.natAdd 4 w)).toNat)=2)

set_option maxRecDepth 5000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 0

private theorem short_data : ModelData 6 := by
  unfold ModelData HostCubic.SquareFree HostCubic.wholeLeave
  decide +kernel

private theorem long_data : ModelData 7 := by
  unfold ModelData HostCubic.SquareFree HostCubic.wholeLeave
  decide +kernel

private def build {s : Nat} (h : ModelData s) : TwoExterior 1 s where
  graph := ⟨modelEdge s,h.1,h.2.1,h.2.2.1⟩
  label := fun _ a => a
  cover := fun u => ⟨0,u,rfl⟩
  injective := fun _ {_ _} e => e
  whole := fun _ => h.2.2.2.1
  odd := fun _ a => by
    change finiteSum (fun v => (modelEdge s (Fin.castAdd s a) v).toNat)%2=1
    rw [h.2.2.2.2.1]
  two := h.2.2.2.2.2

/-- Both explicit models realize the full raw two-exterior predicate,
with the first four slots literally the four labelled core vertices. -/
theorem canonical_two_exterior_models :
    (∃ T : TwoExterior 1 6, T.graph.edge=modelEdge 6 ∧ ∀ a : Fin 4,T.label 0 a=a) ∧
    (∃ T : TwoExterior 1 7, T.graph.edge=modelEdge 7 ∧ ∀ a : Fin 4,T.label 0 a=a) :=
  ⟨⟨build short_data,rfl,fun _ => rfl⟩,⟨build long_data,rfl,fun _ => rfl⟩⟩

/-- The exact achievable pairs of marked square count and exterior size. -/
theorem raw_two_exterior_sizes_iff (p s : Nat) (hp : 0<p) :
    Nonempty (TwoExterior p s) ↔ p=1 ∧ (s=6 ∨ s=7) := by
  constructor
  · rintro ⟨T⟩
    obtain ⟨_,p1,models⟩ := raw_two_exterior_classification T hp
    exact ⟨p1,models.imp And.left And.left⟩
  · rintro ⟨rfl,rfl|rfl⟩
    · exact ⟨build short_data⟩
    · exact ⟨build long_data⟩

#print axioms canonical_two_exterior_models
#print axioms raw_two_exterior_sizes_iff

end Erdos552.RawSquareHost
