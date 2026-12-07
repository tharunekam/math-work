module
prelude
public import NineSeeds
public import Init.Data.List.Perm
public import Init.Data.List.Pairwise
public import Init.Data.List.Nat.Range
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation
open NineSeeds (edge)

def vertices (v : Frame Nat) : List Nat := [v.a,v.b,v.c,v.d]

instance (v : Frame Nat) : Decidable v.Distinct := by
  unfold Frame.Distinct
  infer_instance

def common (w x y : Nat) : List Nat :=
  (List.range 9).filter (fun i => decide (x ≠ i ∧ y ≠ i ∧ edge w x i = edge w y i))

def block (w : Nat) (a b c d : Nat) : Bool :=
  let v : Frame Nat := ⟨a,b,c,d⟩
  decide (¬ (v.Distinct ∧ admissible (shape (edge w) v)))

def pairTest (w x y : Nat) : Bool :=
  let c := common w x y
  if c.length < 4 then true else
    c.all (fun a => c.all (fun b => c.all (fun z => c.all (block w a b z))))

def chartTest (w : Nat) : Bool :=
  (List.range 9).all (fun x => (List.range 9).all (fun y => if x < y then pairTest w x y else true))

private theorem vertices_nodup {v : Frame Nat} (h : v.Distinct) : (vertices v).Nodup := by
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := h
  simp [vertices, List.nodup_cons, ab,ac,ad,bc,bd,cd]

private theorem common_of {w x y z : Nat} (hz : z < 9) (xne : x ≠ z) (yne : y ≠ z)
    (same : edge w x z = edge w y z) : z ∈ common w x y :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hz, decide_eq_true ⟨xne,yne,same⟩⟩

/-- Distinct outside sites in an admissible frame differ on at least one of the four raw hues. -/
theorem separates {w : Nat} (pass : chartTest w = true) (x y : Nat)
    (hx : x < 9) (hy : y < 9) (lt : x < y) (v : Frame Nat) (hv : NineSeeds.valid v)
    (xout : v.Avoids x) (yout : v.Avoids y) (hs : admissible (shape (edge w) v)) :
    ¬ (∀ z ∈ vertices v, edge w x z = edge w y z) := by
  intro same
  have ht := List.all_eq_true.mp (List.all_eq_true.mp pass x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)
  change (if x < y then pairTest w x y else true) = true at ht
  rw [if_pos lt] at ht
  obtain ⟨va,vb,vc,vd,nd⟩ := hv
  obtain ⟨xa,xb,xc,xd⟩ := xout
  obtain ⟨ya,yb,yc,yd⟩ := yout
  let cs := common w x y
  have a : v.a ∈ cs := common_of va xa ya (same _ (by simp [vertices]))
  have b : v.b ∈ cs := common_of vb xb yb (same _ (by simp [vertices]))
  have c : v.c ∈ cs := common_of vc xc yc (same _ (by simp [vertices]))
  have d : v.d ∈ cs := common_of vd xd yd (same _ (by simp [vertices]))
  have sub : vertices v ⊆ cs := by
    intro z hz
    simp only [vertices,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with eq|eq|eq|eq
    · exact eq ▸ a
    · exact eq ▸ b
    · exact eq ▸ c
    · exact eq ▸ d
  have four : 4 ≤ cs.length := (vertices_nodup nd).length_le_of_subset sub
  change (if cs.length < 4 then true else
    cs.all (fun a => cs.all (fun b => cs.all (fun z => cs.all (block w a b z))))) = true at ht
  rw [if_neg (Nat.not_lt_of_ge four)] at ht
  have final := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ht v.a a) v.b b) v.c c) v.d d
  exact (of_decide_eq_true final) ⟨nd,hs⟩

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.separates
