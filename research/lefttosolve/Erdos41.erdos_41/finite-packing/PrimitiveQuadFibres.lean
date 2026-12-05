module

prelude
public import PrimitiveQuadDegree
public import PrimitiveQuarticMass
public import Init.Data.List.Sublist

@[expose] public section
namespace Erdos41.PrimitiveQuadFibres

open PrimitiveQuadDegree IntegerHistogram

/-- A fixed-coordinate fibre of distinct four-slot records, using any
representation that is injective on the listed records. -/
theorem degree {α : Type} (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List α) (distinct : rows.Nodup) (a b c e : α → Nat) (d : Int)
    (recover : ∀ r∈rows, ∀ s∈rows, a r=a s → b r=b s → c r=c s → e r=e s → r=s)
    (valid : ∀ r∈rows, P (b r) ∧ P (c r) ∧ P (e r) ∧ b r≠c r ∧ b r≠e r)
    (fixed : ∀ r∈rows, (a r:Int)+b r-c r-e r=d) (x : Nat) :
    (rows.filter fun r => decide (a r=x)).length≤2 := by
  let keep := rows.filter fun r => decide (a r=x)
  let view (r : α) : Completion := ⟨b r,c r,e r⟩
  have inside {r : α} (hr : r∈keep) : r∈rows ∧ a r=x := by
    obtain ⟨m,h⟩ := List.mem_filter.mp hr
    exact ⟨m,of_decide_eq_true h⟩
  have sub : keep.Sublist rows := by apply List.filter_sublist
  have nd := List.Nodup.sublist sub distinct
  have points : (keep.map view).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro r s hr hs different same
    apply different
    apply recover r (inside hr).1 s (inside hs).1 ((inside hr).2.trans (inside hs).2.symm)
    · exact congrArg Completion.partner same
    · exact congrArg Completion.left same
    · exact congrArg Completion.right same
  have pass := two_completions P unique x d (keep.map view) points
    (by
      intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      exact valid r (inside hr).1)
    (by
      intro t ht
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
      have h := fixed r (inside hr).1
      change (x:Int)+b r-c r-e r=d
      simpa only [(inside hr).2] using h)
  simpa only [List.length_map] using pass

structure Quad where
  a : Nat
  b : Nat
  c : Nat
  e : Nat

def Admissible (P : Nat → Prop) (r : Quad) : Prop :=
  P r.a ∧ P r.b ∧ P r.c ∧ P r.e ∧ r.a≠r.c ∧ r.a≠r.e ∧ r.b≠r.c ∧ r.b≠r.e

private theorem eq_slots {r s : Quad} (ha : r.a=s.a) (hb : r.b=s.b)
    (hc : r.c=s.c) (he : r.e=s.e) : r=s := by
  cases r
  cases s
  simp_all

/-- All four fixed-coordinate bounds for primitive B₃ representations. -/
theorem marginals (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List Quad) (sites : List Nat) (distinct : rows.Nodup)
    (valid : ∀r∈rows,Admissible P r)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (d : Int) (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d) :
    ∀ coord ∈ [Quad.a,Quad.b,Quad.c,Quad.e], (∀r∈rows,coord r∈sites) ∧
      (∀x∈sites,(rows.filter fun r => decide (coord r=x)).length≤2) := by
  intro coord hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · refine ⟨fun r hr => (covered r hr).1,?_⟩
    intro x _
    refine degree P unique rows distinct Quad.a Quad.b Quad.c Quad.e d ?_ ?_ fixed x
    · exact fun _ _ _ _ => eq_slots
    · intro r hr
      obtain ⟨_,hb,hc,he,_,_,hbc,hbe⟩ := valid r hr
      exact ⟨hb,hc,he,hbc,hbe⟩
  · refine ⟨fun r hr => (covered r hr).2.1,?_⟩
    intro x _
    refine degree P unique rows distinct Quad.b Quad.a Quad.c Quad.e d ?_ ?_ ?_ x
    · exact fun _ _ _ _ hb ha hc he => eq_slots ha hb hc he
    · intro r hr
      obtain ⟨ha,_,hc,he,hac,hae,_,_⟩ := valid r hr
      exact ⟨ha,hc,he,hac,hae⟩
    · intro r hr
      have h := fixed r hr
      change (r.b:Int)+r.a-r.c-r.e=d
      omega
  · refine ⟨fun r hr => (covered r hr).2.2.1,?_⟩
    intro x _
    refine degree P unique rows distinct Quad.c Quad.e Quad.a Quad.b (-d) ?_ ?_ ?_ x
    · exact fun _ _ _ _ hc he ha hb => eq_slots ha hb hc he
    · intro r hr
      obtain ⟨ha,hb,_,he,_,hae,_,hbe⟩ := valid r hr
      exact ⟨he,ha,hb,Ne.symm hae,Ne.symm hbe⟩
    · intro r hr
      have h := fixed r hr
      change (r.c:Int)+r.e-r.a-r.b= -d
      omega
  · refine ⟨fun r hr => (covered r hr).2.2.2,?_⟩
    intro x _
    refine degree P unique rows distinct Quad.e Quad.c Quad.a Quad.b (-d) ?_ ?_ ?_ x
    · exact fun _ _ _ _ he hc ha hb => eq_slots ha hb hc he
    · intro r hr
      obtain ⟨ha,hb,hc,_,hac,_,hbc,_⟩ := valid r hr
      exact ⟨hc,ha,hb,Ne.symm hac,Ne.symm hbc⟩
    · intro r hr
      have h := fixed r hr
      change (r.e:Int)+r.c-r.a-r.b= -d
      omega

theorem weighted (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List Quad) (sites : List Nat) (distinct : rows.Nodup)
    (valid : ∀r∈rows,Admissible P r)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (d : Int) (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d) (w : Nat → Int) :
    total (fun r => w r.a*w r.b*w r.c*w r.e) rows ≤ 2*total (fun x => (w x)^4) sites :=
  PrimitiveQuarticMass.weighted_primitive rows sites Quad.a Quad.b Quad.c Quad.e w
    (marginals P unique rows sites distinct valid covered d fixed)

theorem weighted_pairs (P : Nat → Prop) (unique : ListTripleBridge.Unique P)
    (rows : List Quad) (sites : List Nat) (distinct : rows.Nodup)
    (valid : ∀r∈rows,Admissible P r)
    (covered : ∀r∈rows,r.a∈sites ∧ r.b∈sites ∧ r.c∈sites ∧ r.e∈sites)
    (d : Int) (fixed : ∀r∈rows,(r.a:Int)+r.b-r.c-r.e=d) (w : Nat → Int) :
    total (fun r => ((w r.a)^2+(w r.b)^2)*((w r.c)^2+(w r.e)^2)) rows ≤
      8*total (fun x => (w x)^4) sites :=
  PrimitiveQuarticMass.weighted_pairs rows sites Quad.a Quad.b Quad.c Quad.e w
    (marginals P unique rows sites distinct valid covered d fixed)

end Erdos41.PrimitiveQuadFibres
#print axioms Erdos41.PrimitiveQuadFibres.degree
#print axioms Erdos41.PrimitiveQuadFibres.weighted
#print axioms Erdos41.PrimitiveQuadFibres.weighted_pairs
