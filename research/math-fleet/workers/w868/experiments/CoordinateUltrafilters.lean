import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.CoordinateUltrafilters
open Set Filter
universe u v
variable {V : Type u} {I : Type v}

def point (x : V) : Set (Set V) := {A | x ∈ A}
def trace (U : Ultrafilter V) : Set (Set V) := {A | A ∈ U}

def Agrees (T : Set (Set V)) (x : V) (p : Set (Set V)) : Prop :=
  ∀ A ∈ T, x ∈ A ↔ A ∈ p

/-- Closure of the principal points in the topology of countable coordinate inspections. -/
def Local (p : Set (Set V)) : Prop :=
  ∀ T : Set (Set V), T.Countable → ∃ x, Agrees T x p

theorem large_agreement (U : Ultrafilter V) [CountableInterFilter (U : Filter V)]
    (T : Set (Set V)) (ct : T.Countable) :
    {x | Agrees T x (trace U)} ∈ U := by
  classical
  let side (A : Set V) : Set V := if A ∈ U then A else Aᶜ
  have large (A : Set V) : side A ∈ U := by
    by_cases h : A ∈ U
    · simp [side,h]
    · simpa [side,h] using (Ultrafilter.compl_mem_iff_notMem.2 h)
  have all : ⋂₀ (side '' T) ∈ (U : Filter V) :=
    (countable_sInter_mem (ct.image side)).2 (by rintro _ ⟨A,_,rfl⟩; exact large A)
  apply mem_of_superset all
  intro x hx A hA
  have h : x ∈ side A := Set.mem_sInter.1 hx _ ⟨A,hA,rfl⟩
  change x ∈ A ↔ A ∈ U
  by_cases ha : A ∈ U <;> simpa [side,ha] using h

theorem local_iff (p : Set (Set V)) :
    Local p ↔ ∃ U : Ultrafilter V, CountableInterFilter (U : Filter V) ∧ p = trace U := by
  classical
  constructor
  · intro h
    have inter (T : Set (Set V)) (ct : T.Countable) (sub : T ⊆ p) : ⋂₀ T ∈ p := by
      obtain ⟨x,hx⟩ := h (insert (⋂₀ T) T) (ct.insert _)
      exact (hx _ (mem_insert _ _)).1 (Set.mem_sInter.2
        (fun A ha => (hx A (mem_insert_of_mem _ ha)).2 (sub ha)))
    have mono (A B : Set V) (ha : A ∈ p) (sub : A ⊆ B) : B ∈ p := by
      obtain ⟨x,hx⟩ := h {A,B} ((countable_singleton B).insert A)
      exact (hx B (by simp)).1 (sub ((hx A (by simp)).2 ha))
    let f := Filter.ofCountableInter p inter mono
    have dual (A : Set V) : Aᶜ ∉ f ↔ A ∈ f := by
      obtain ⟨x,hx⟩ := h {A,Aᶜ} ((countable_singleton Aᶜ).insert A)
      change Aᶜ ∉ p ↔ A ∈ p
      rw [← hx Aᶜ (by simp), ← hx A (by simp)]
      simp
    let U := Ultrafilter.ofComplNotMemIff f dual
    refine ⟨U,?_,rfl⟩
    change CountableInterFilter (Filter.ofCountableInter p inter mono)
    infer_instance
  · rintro ⟨U,c,rfl⟩ T ct
    let _ := c
    exact Filter.nonempty_of_mem (large_agreement U T ct)

def EdgeLimit (G : SimpleGraph V) (p q : Set (Set V)) : Prop :=
  ∀ T S : Set (Set V), T.Countable → S.Countable →
    ∃ x y, G.Adj x y ∧ Agrees T x p ∧ Agrees S y q

theorem edge_limit_iff (G : SimpleGraph V) (U W : Ultrafilter V)
    [CountableInterFilter (U : Filter V)] [CountableInterFilter (W : Filter V)] :
    EdgeLimit G (trace U) (trace W) ↔
      ∀ A ∈ U, ∀ B ∈ W, ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  constructor
  · intro h A hA B hB
    obtain ⟨x,y,xy,hx,hy⟩ := h {A} {B} (countable_singleton A) (countable_singleton B)
    exact ⟨x,(hx A (by simp)).2 hA,y,(hy B (by simp)).2 hB,xy⟩
  · intro h T S ct cs
    obtain ⟨x,hx,y,hy,xy⟩ := h _ (large_agreement U T ct) _ (large_agreement W S cs)
    exact ⟨x,y,xy,hx,hy⟩

theorem principal_edge_limit (G : SimpleGraph V) (x y : V) :
    EdgeLimit G (point x) (point y) ↔ G.Adj x y := by
  constructor
  · intro h
    obtain ⟨a,b,ab,ha,hb⟩ := h {{x}} {{y}} (countable_singleton _) (countable_singleton _)
    have ax : a = x := (ha {x} (by simp)).2 (by simp [point])
    have by' : b = y := (hb {y} (by simp)).2 (by simp [point])
    simpa [ax,by'] using ab
  · exact fun xy _ _ _ _ => ⟨x,y,xy,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

/-- In the absence of nonprincipal countably complete ultrafilters, even the
closure of the edge image consists entirely of its original principal edges. -/
theorem closed_edge_image (G : SimpleGraph V)
    (principal : ∀ U : Ultrafilter V, CountableInterFilter (U : Filter V) →
      ∃ x, U = pure x) (p q : Set (Set V)) :
    EdgeLimit G p q ↔ ∃ x y, p = point x ∧ q = point y ∧ G.Adj x y := by
  constructor
  · intro h
    have lp : Local p := by
      intro T ct
      obtain ⟨x,_,_,hx,_⟩ := h T ∅ ct countable_empty
      exact ⟨x,hx⟩
    have lq : Local q := by
      intro S cs
      obtain ⟨_,y,_,_,hy⟩ := h ∅ S countable_empty cs
      exact ⟨y,hy⟩
    obtain ⟨U,c,rfl⟩ := (local_iff p).1 lp
    obtain ⟨W,d,rfl⟩ := (local_iff q).1 lq
    obtain ⟨x,rfl⟩ := principal U c
    obtain ⟨y,rfl⟩ := principal W d
    exact ⟨x,y,rfl,rfl,(principal_edge_limit G x y).1 h⟩
  · rintro ⟨x,y,rfl,rfl,xy⟩
    exact (principal_edge_limit G x y).2 xy


def Matches (T : Set I) (a p : Set I) : Prop := ∀ i ∈ T, i ∈ a ↔ i ∈ p

def NonedgeCertificates (R : Set I → Set I → Prop) : Prop :=
  ∀ p q, ¬ R p q → ∃ T S : Set I, T.Countable ∧ S.Countable ∧
    ∀ a b, Matches T a p → Matches S b q → ¬ R a b

theorem limit_has_certificates (G : SimpleGraph V) : NonedgeCertificates (EdgeLimit G) := by
  classical
  intro p q h
  have ex : ∃ T S : Set (Set V), T.Countable ∧ S.Countable ∧
      ¬ ∃ x y, G.Adj x y ∧ Agrees T x p ∧ Agrees S y q := by
    by_contra bad
    apply h
    intro T S ct cs
    by_contra miss
    exact bad ⟨T,S,ct,cs,miss⟩
  obtain ⟨T,S,ct,cs,miss⟩ := ex
  refine ⟨T,S,ct,cs,?_⟩
  intro a b ha hb lim
  obtain ⟨x,y,xy,hx,hy⟩ := lim T S ct cs
  exact miss ⟨x,y,xy,fun A hA => (hx A hA).trans (ha A hA),
    fun B hB => (hy B hB).trans (hb B hB)⟩

def imagePoint (f : V → Set I) (U : Ultrafilter V) : Set I :=
  {i | {x | i ∈ f x} ∈ U}

theorem image_agreement (f : V → Set I) (U : Ultrafilter V)
    [CountableInterFilter (U : Filter V)] (T : Set I) (ct : T.Countable) :
    {x | Matches T (f x) (imagePoint f U)} ∈ U := by
  let coord (i : I) : Set V := {x | i ∈ f x}
  apply mem_of_superset (large_agreement U (coord '' T) (ct.image coord))
  intro x hx i hi
  exact hx (coord i) ⟨i,hi,rfl⟩

/-- Any edge-preserving map into a relation with countable nonedge certificates
must preserve the universal limit relation at countably complete ultrafilters. -/
theorem image_preserves_limits (G : SimpleGraph V) (R : Set I → Set I → Prop)
    (cert : NonedgeCertificates R) (f : V → Set I)
    (hom : ∀ x y, G.Adj x y → R (f x) (f y)) (U W : Ultrafilter V)
    [CountableInterFilter (U : Filter V)] [CountableInterFilter (W : Filter V)]
    (lim : EdgeLimit G (trace U) (trace W)) : R (imagePoint f U) (imagePoint f W) := by
  classical
  by_contra miss
  obtain ⟨T,S,ct,cs,sep⟩ := cert _ _ miss
  obtain ⟨x,hx,y,hy,xy⟩ := (edge_limit_iff G U W).1 lim _ (image_agreement f U T ct)
    _ (image_agreement f W S cs)
  exact sep (f x) (f y) hx hy (hom x y xy)

theorem independent_member (G : SimpleGraph V) (H : SimpleGraph (Set I))
    (cert : NonedgeCertificates H.Adj) (f : V → Set I)
    (hom : ∀ x y, G.Adj x y → H.Adj (f x) (f y)) (U : Ultrafilter V)
    [CountableInterFilter (U : Filter V)] :
    ∃ A ∈ U, ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
  classical
  obtain ⟨T,S,ct,cs,sep⟩ := cert (imagePoint f U) _ (H.loopless.irrefl _)
  refine ⟨_,inter_mem (image_agreement f U T ct) (image_agreement f U S cs),?_⟩
  intro x hx y hy xy
  exact sep (f x) (f y) hx.1 hy.2 (hom x y xy)

end W868.CoordinateUltrafilters
#print axioms W868.CoordinateUltrafilters.large_agreement
#print axioms W868.CoordinateUltrafilters.local_iff
#print axioms W868.CoordinateUltrafilters.edge_limit_iff
#print axioms W868.CoordinateUltrafilters.principal_edge_limit
#print axioms W868.CoordinateUltrafilters.closed_edge_image
#print axioms W868.CoordinateUltrafilters.limit_has_certificates
#print axioms W868.CoordinateUltrafilters.image_agreement
#print axioms W868.CoordinateUltrafilters.image_preserves_limits
#print axioms W868.CoordinateUltrafilters.independent_member
