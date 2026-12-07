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

set_option autoImplicit false
set_option warningAsError true

namespace W868.NonedgeThreshold
open Set Filter
open W868.CoordinateUltrafilters
universe u
variable {V : Type u}

def pointEmbedding : V ↪ Set (Set V) :=
  ⟨point, by
    intro x y h
    have a : ({x} : Set V) ∈ point x := by simp [point]
    have b : ({x} : Set V) ∈ point y := h ▸ a
    exact (show y = x from b).symm⟩

def AllPrincipal (V : Type u) : Prop :=
  ∀ U : Ultrafilter V, CountableInterFilter (U : Filter V) → ∃ x, U = pure x

theorem image_is_limit (h : AllPrincipal V) (G : SimpleGraph V) :
    (G.map (pointEmbedding (V := V))).Adj = EdgeLimit G := by
  funext p q
  apply propext
  rw [SimpleGraph.map_adj,closed_edge_image G h]
  constructor
  · rintro ⟨x,y,xy,rfl,rfl⟩
    exact ⟨x,y,rfl,rfl,xy⟩
  · rintro ⟨x,y,rfl,rfl,xy⟩
    exact ⟨x,y,xy,rfl,rfl⟩

theorem all_graphs_embedding (h : AllPrincipal V) (G : SimpleGraph V) :
    ∃ (I : Type u) (H : SimpleGraph (Set I)) (f : V ↪ Set I),
      NonedgeCertificates H.Adj ∧ (∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) ∧
      (∀ p q, H.Adj p q → ∃ x y, p = f x ∧ q = f y) := by
  refine ⟨Set V,G.map pointEmbedding,pointEmbedding,?_,fun _ _ => SimpleGraph.map_adj_apply,?_⟩
  · rw [image_is_limit h G]
    exact limit_has_certificates G
  · intro p q pq
    obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj pointEmbedding G p q).1 pq
    exact ⟨x,y,rfl,rfl⟩

/-- Even the weakest universal demand on triangle-free graphs on this carrier
is equivalent to the existence of induced representations for every graph. -/
theorem sharp_threshold [Infinite V] [LinearOrder V] :
    AllPrincipal V ↔ ∀ G : SimpleGraph V, G.CliqueFree 3 →
      ∃ (I : Type u) (H : SimpleGraph (Set I)) (f : V → Set I),
        NonedgeCertificates H.Adj ∧ ∀ x y, G.Adj x y → H.Adj (f x) (f y) := by
  classical
  constructor
  · intro all G _
    obtain ⟨I,H,f,cert,iso,_⟩ := all_graphs_embedding all G
    exact ⟨I,H,f,cert,fun x y xy => (iso x y).2 xy⟩
  · intro represent U c
    let _ := c
    by_contra np
    have free (a : V) : ({a} : Set V) ∉ U := by
      intro ha
      obtain ⟨x,_,hx⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton a) ha
      exact np ⟨x,hx⟩
    have card : Cardinal.mk (V × V) = Cardinal.mk V := by
      simpa only [Cardinal.mk_prod,Cardinal.lift_id] using
        (Cardinal.mul_eq_self (Cardinal.aleph0_le_mk V))
    let e := Classical.choice (Cardinal.eq.mp card)
    let G := (W868.ShiftCertificates.graph (V := V)).map (e : (V × V) ≃ V).toEmbedding
    have tf : G.CliqueFree 3 :=
      SimpleGraph.cliqueFree_map_iff.2 W868.ShiftCertificates.triangle_free
    obtain ⟨I,H,f,cert,hom⟩ := represent G tf
    apply W868.ShiftCertificates.no_cube_hom U free H cert
    exact ⟨fun x => f (e x),fun x y xy => hom _ _ (SimpleGraph.map_adj_apply.2 xy)⟩

end W868.NonedgeThreshold
#print axioms W868.NonedgeThreshold.image_is_limit
#print axioms W868.NonedgeThreshold.all_graphs_embedding
#print axioms W868.NonedgeThreshold.sharp_threshold
