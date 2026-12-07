import Mathlib.Data.Fintype.Card

namespace Erdos132.ColourProfile

abbrev Graph (n k : Nat) := Fin n → Fin n → Fin k

structure Relabelling {n k : Nat} (A B : Graph n k) where
  vertices : Fin n ≃ Fin n
  hues : Fin k ≃ Fin k
  edges : ∀ i j, i ≠ j → B (vertices i) (vertices j) = hues (A i j)

noncomputable def countOn {α : Type} [Fintype α] (p : α → Prop) : Nat := by
  classical
  exact Fintype.card {i : α // p i}

theorem countOn_eq {α β : Type} [Fintype α] [Fintype β] {p : α → Prop} {q : β → Prop}
    (e : α ≃ β) (same : ∀ i, p i ↔ q (e i)) : countOn p = countOn q := by
  classical
  let f : {i : α // p i} ≃ {j : β // q j} :=
    { toFun := fun x => ⟨e x.val,(same x.val).1 x.property⟩
      invFun := fun y => ⟨e.symm y.val,(same (e.symm y.val)).2 (by simpa using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Fintype.card_congr f

noncomputable abbrev tally {n : Nat} (p : Fin n → Prop) := countOn p

theorem tally_eq {n : Nat} {p q : Fin n → Prop} (e : Fin n ≃ Fin n)
    (same : ∀ i, p i ↔ q (e i)) : tally p = tally q := countOn_eq e same

noncomputable def row {n k : Nat} (A : Graph n k) (i : Fin n) (c : Fin k) : Nat :=
  tally fun j => j ≠ i ∧ A i j = c

def rename {k : Nat} (h : Fin k ≃ Fin k) (r : Fin k → Nat) (c : Fin k) : Nat :=
  r (h.symm c)

theorem rename_injective {k : Nat} (h : Fin k ≃ Fin k) : Function.Injective (rename h) := by
  intro a b eq
  funext c
  simpa [rename] using congrFun eq (h c)

theorem neighbor {n k : Nat} {A B : Graph n k} (e : Relabelling A B) (i j : Fin n)
    (c : Fin k) : (j ≠ i ∧ A i j = c) ↔
      (e.vertices j ≠ e.vertices i ∧ B (e.vertices i) (e.vertices j) = e.hues c) := by
  constructor
  · rintro ⟨ne,eq⟩
    exact ⟨e.vertices.injective.ne ne,(e.edges i j ne.symm).trans (congrArg e.hues eq)⟩
  · rintro ⟨ne,eq⟩
    have distinct : j ≠ i := fun same => ne (congrArg e.vertices same)
    exact ⟨distinct,e.hues.injective ((e.edges i j distinct.symm).symm.trans eq)⟩

theorem row_apply {n k : Nat} {A B : Graph n k} (e : Relabelling A B)
    (i : Fin n) (c : Fin k) : row A i c = row B (e.vertices i) (e.hues c) :=
  tally_eq e.vertices (fun j => neighbor e i j c)

theorem row_relabel {n k : Nat} {A B : Graph n k} (e : Relabelling A B) (i : Fin n) :
    row B (e.vertices i) = rename e.hues (row A i) := by
  funext c
  obtain ⟨a,rfl⟩ := e.hues.surjective c
  simpa [rename] using (row_apply e i a).symm

noncomputable def neighborProfile {n k : Nat} (A : Graph n k) (i : Fin n)
    (c : Fin k) (r : Fin k → Nat) : Nat :=
  tally fun j => (j ≠ i ∧ A i j = c) ∧ row A j = r

theorem neighbors_relabel {n k : Nat} {A B : Graph n k} (e : Relabelling A B)
    (i : Fin n) (c : Fin k) (r : Fin k → Nat) :
    neighborProfile A i c r = neighborProfile B (e.vertices i) (e.hues c) (rename e.hues r) := by
  apply tally_eq e.vertices
  intro j
  constructor
  · rintro ⟨h,eq⟩
    exact ⟨(neighbor e i j c).1 h,(row_relabel e j).trans (congrArg (rename e.hues) eq)⟩
  · rintro ⟨h,eq⟩
    exact ⟨(neighbor e i j c).2 h,rename_injective e.hues ((row_relabel e j).symm.trans eq)⟩

/-- An attached vertex has a prescribed multiset of spoke hues in every
vertex-profile block. This includes empty and repeated profile blocks. -/
theorem attachment_count {n k : Nat} {A B : Graph n k} (e : Relabelling A B)
    {s t : Fin n → Fin k} (attached : ∀ i, t (e.vertices i) = e.hues (s i))
    {P Q : Fin n → Prop} (profile : ∀ i, P i ↔ Q (e.vertices i)) (c : Fin k) :
    tally (fun i => P i ∧ s i = c) = tally (fun j => Q j ∧ t j = e.hues c) := by
  apply tally_eq e.vertices
  intro i
  constructor
  · rintro ⟨hp,hc⟩
    exact ⟨(profile i).1 hp,(attached i).trans (congrArg e.hues hc)⟩
  · rintro ⟨hq,hc⟩
    exact ⟨(profile i).2 hq,e.hues.injective ((attached i).symm.trans hc)⟩

noncomputable def spokePairs {n k : Nat} (A : Graph n k) (s : Fin n → Fin k)
    (a b c : Fin k) : Nat :=
  countOn (fun ij : Fin n × Fin n => (ij.2 ≠ ij.1 ∧ A ij.1 ij.2 = c) ∧
    s ij.1 = a ∧ s ij.2 = b)

theorem spoke_pairs_relabel {n k : Nat} {A B : Graph n k} (e : Relabelling A B)
    {s t : Fin n → Fin k} (attached : ∀ i, t (e.vertices i) = e.hues (s i))
    (a b c : Fin k) : spokePairs A s a b c =
      spokePairs B t (e.hues a) (e.hues b) (e.hues c) := by
  apply countOn_eq (Equiv.prodCongr e.vertices e.vertices)
  rintro ⟨i,j⟩
  constructor
  · rintro ⟨h,ha,hb⟩
    exact ⟨(neighbor e i j c).1 h,(attached i).trans (congrArg e.hues ha),
      (attached j).trans (congrArg e.hues hb)⟩
  · rintro ⟨h,ha,hb⟩
    exact ⟨(neighbor e i j c).2 h,e.hues.injective ((attached i).symm.trans ha),
      e.hues.injective ((attached j).symm.trans hb)⟩

end Erdos132.ColourProfile
#print axioms Erdos132.ColourProfile.row_relabel
#print axioms Erdos132.ColourProfile.neighbors_relabel
#print axioms Erdos132.ColourProfile.attachment_count
#print axioms Erdos132.ColourProfile.spoke_pairs_relabel
