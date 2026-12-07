import W868Draft.CoordinateUltrafilters

set_option autoImplicit false
set_option warningAsError true

namespace W868.ShiftCertificates
open Set Filter
open W868.CoordinateUltrafilters
universe u v
variable {V : Type u} {I : Type v}

def square (U : Ultrafilter V) : Ultrafilter (V × V) :=
  U.bind (fun a => U.map (fun b => (a,b)))

theorem mem_square (U : Ultrafilter V) (A : Set (V × V)) :
    A ∈ square U ↔ {a | {b | (a,b) ∈ A} ∈ U} ∈ U := Iff.rfl

instance square_complete (U : Ultrafilter V) [CountableInterFilter (U : Filter V)] :
    CountableInterFilter ((square U : Ultrafilter (V × V)) : Filter (V × V)) := by
  change CountableInterFilter ((U : Filter V).curry (U : Filter V))
  infer_instance

/-- A shift along two successive increasing or two successive decreasing ordered pairs. -/
def Step [LinearOrder V] (p q : V × V) : Prop :=
  p.2 = q.1 ∧ ((p.1 < p.2 ∧ q.1 < q.2) ∨ (p.2 < p.1 ∧ q.2 < q.1))

def graph [LinearOrder V] : SimpleGraph (V × V) where
  Adj p q := Step p q ∨ Step q p
  symm := ⟨fun {_ _} h => h.symm⟩
  loopless := ⟨by
    rintro ⟨a,b⟩ h
    rcases h with h | h <;> obtain ⟨eq,hh⟩ := h <;>
      change b = a at eq <;> subst b <;> simp at hh⟩

theorem triangle_free [LinearOrder V] : (graph (V := V)).CliqueFree 3 := by
  classical
  intro t ht
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,xy,xz,yz,_⟩ := SimpleGraph.is3Clique_iff.mp ht
  change Step (a,b) (c,d) ∨ Step (c,d) (a,b) at xy
  change Step (a,b) (e,f) ∨ Step (e,f) (a,b) at xz
  change Step (c,d) (e,f) ∨ Step (e,f) (c,d) at yz
  simp only [Step] at xy xz yz
  grind

theorem joined_pair (U : Ultrafilter V) {A : Set (V × V)} (large : A ∈ square U) :
    ∃ a b c, (a,b) ∈ A ∧ (b,c) ∈ A := by
  let rows := {a | {b | (a,b) ∈ A} ∈ U}
  have hr : rows ∈ U := (mem_square U A).1 large
  obtain ⟨a,ha⟩ := U.nonempty_of_mem hr
  have row : {b | (a,b) ∈ A} ∈ U := ha
  obtain ⟨b,ab,hb⟩ := U.nonempty_of_mem (inter_mem row hr)
  obtain ⟨c,bc⟩ := U.nonempty_of_mem (show {c | (b,c) ∈ A} ∈ U from hb)
  exact ⟨a,b,c,ab,bc⟩

theorem edge_in_large_set [LinearOrder V] (U : Ultrafilter V)
    (free : ∀ a : V, ({a} : Set V) ∉ U) {A : Set (V × V)} (large : A ∈ square U) :
    ∃ x ∈ A, ∃ y ∈ A, (graph (V := V)).Adj x y := by
  let up : Set (V × V) := {p | p.1 < p.2}
  let down : Set (V × V) := {p | p.2 < p.1}
  have different : up ∪ down ∈ square U := by
    apply (mem_square U _).2
    apply mem_of_superset (univ_mem : (univ : Set V) ∈ (U : Filter V))
    intro a _
    apply mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 (free a))
    intro b hb
    change a < b ∨ b < a
    exact lt_or_gt_of_ne (Ne.symm (show b ≠ a from hb))
  rcases (square U).union_mem_iff.1 different with hu | hd
  · obtain ⟨a,b,c,ab,bc⟩ := joined_pair U (inter_mem large hu)
    exact ⟨(a,b),ab.1,(b,c),bc.1,Or.inl ⟨rfl,Or.inl ⟨ab.2,bc.2⟩⟩⟩
  · obtain ⟨a,b,c,ab,bc⟩ := joined_pair U (inter_mem large hd)
    exact ⟨(a,b),ab.1,(b,c),bc.1,Or.inl ⟨rfl,Or.inr ⟨ab.2,bc.2⟩⟩⟩

theorem no_cube_hom [LinearOrder V] (U : Ultrafilter V) [CountableInterFilter (U : Filter V)]
    (free : ∀ a : V, ({a} : Set V) ∉ U) (H : SimpleGraph (Set I))
    (cert : NonedgeCertificates H.Adj) :
    ¬ ∃ f : (V × V) → Set I, ∀ x y, (graph (V := V)).Adj x y → H.Adj (f x) (f y) := by
  rintro ⟨f,hom⟩
  obtain ⟨A,large,ind⟩ := independent_member (graph (V := V)) H cert f hom (square U)
  obtain ⟨x,hx,y,hy,xy⟩ := edge_in_large_set U free large
  exact ind x hx y hy xy

end W868.ShiftCertificates
#print axioms W868.ShiftCertificates.mem_square
#print axioms W868.ShiftCertificates.square_complete
#print axioms W868.ShiftCertificates.triangle_free
#print axioms W868.ShiftCertificates.joined_pair
#print axioms W868.ShiftCertificates.edge_in_large_set
#print axioms W868.ShiftCertificates.no_cube_hom
