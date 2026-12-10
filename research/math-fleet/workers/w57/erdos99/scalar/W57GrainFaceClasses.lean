import Mathlib

namespace W57.GrainFaceClasses

def residue (i j : ℤ) : ℤ := (i + 2*j) % 3

def UpIncident (x y i j : ℤ) : Prop :=
  (x=i ∧ y=j) ∨ (x=i+1 ∧ y=j) ∨ (x=i ∧ y=j+1)

def DownIncident (x y i j : ℤ) : Prop :=
  (x=i+1 ∧ y=j) ∨ (x=i ∧ y=j+1) ∨ (x=i+1 ∧ y=j+1)

/-- Every label belongs to an up triangle of each anchor residue. -/
theorem up_anchor_exists (x y r : ℤ) (h0 : 0 ≤ r) (h3 : r < 3) :
    ∃ i j : ℤ, UpIncident x y i j ∧ residue i j = r := by
  have h : residue x y = r ∨ residue (x-1) y = r ∨
      residue x (y-1) = r := by
    unfold residue
    omega
  rcases h with h | h | h
  · refine ⟨x, y, ?_, h⟩
    exact Or.inl ⟨rfl,rfl⟩
  · refine ⟨x-1, y, ?_, h⟩
    unfold UpIncident
    omega
  · refine ⟨x, y-1, ?_, h⟩
    unfold UpIncident
    omega

/-- The up anchor is unique at a specified residue. -/
theorem up_anchor_unique (x y i j k l : ℤ)
    (ha : UpIncident x y i j) (hb : UpIncident x y k l)
    (hc : residue i j = residue k l) : i=k ∧ j=l := by
  unfold UpIncident residue at *
  omega

/-- Every label belongs to a down triangle of each anchor residue. -/
theorem down_anchor_exists (x y r : ℤ) (h0 : 0 ≤ r) (h3 : r < 3) :
    ∃ i j : ℤ, DownIncident x y i j ∧ residue i j = r := by
  have h : residue (x-1) y = r ∨ residue x (y-1) = r ∨
      residue (x-1) (y-1) = r := by
    unfold residue
    omega
  rcases h with h | h | h
  · refine ⟨x-1, y, ?_, h⟩
    unfold DownIncident
    omega
  · refine ⟨x, y-1, ?_, h⟩
    unfold DownIncident
    omega
  · refine ⟨x-1, y-1, ?_, h⟩
    unfold DownIncident
    omega

/-- The down anchor is unique at a specified residue. -/
theorem down_anchor_unique (x y i j k l : ℤ)
    (ha : DownIncident x y i j) (hb : DownIncident x y k l)
    (hc : residue i j = residue k l) : i=k ∧ j=l := by
  unfold DownIncident residue at *
  omega

/-- Only local class uniqueness is needed for disjoint original faces. -/
theorem class_disjoint {V F C : Type*} [DecidableEq V] [DecidableEq F]
    [DecidableEq C] (faces : Finset F) (verts : F → Finset V)
    (color : F → C)
    (h : ∀ f ∈ faces, ∀ g ∈ faces, ∀ v ∈ verts f,
      v ∈ verts g → color f = color g → f=g)
    (c : C) (f g : F) (hf : f ∈ faces.filter (fun f => color f=c))
    (hg : g ∈ faces.filter (fun f => color f=c)) (hne : f≠g) :
    Disjoint (verts f) (verts g) := by
  rw [Finset.mem_filter] at hf hg
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact hne (h f hf.1 g hg.1 v hv hw (hf.2.trans hg.2.symm))

/-- Subtraction-free incidence budget after discarding deficient fans. -/
theorem face_budget (n b s z f total : ℕ)
    (h : 2*n ≤ total+2+b) (hz : z ≤ b+3*s)
    (hf : total ≤ f+s+7*z) :
    2*n ≤ f+2+8*b+22*s := by omega

#print axioms up_anchor_exists
#print axioms up_anchor_unique
#print axioms down_anchor_exists
#print axioms down_anchor_unique
#print axioms class_disjoint
#print axioms face_budget

end W57.GrainFaceClasses
