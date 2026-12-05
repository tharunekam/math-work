import FleetHelpers.RegisteredLinkDefs

namespace FleetHelpers.RegistrationBasis

open FleetHelpers.LinkCases FleetHelpers.LinkCertificate FleetHelpers.LinkGeometry
open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks

def faces (n : Nat) (t : List Nat) : List Nat :=
  ((pairs n).zipIdx.filter (fun e => e.1.all (fun i => decide (i ∈ t)))).map Prod.snd

def Local (n : Nat) (t : List Nat) : Prop :=
  corner n (faces n t) = asEdge n t ∧
  ∀ e ∈ (asEdge n t).powersetCard 2, ∃ i ∈ faces n t,
    i < (pairRows n).length ∧ pairAt n i = e

instance (n : Nat) (t : List Nat) : Decidable (Local n t) := by unfold Local; infer_instance

def Basis (n : Nat) : Prop :=
  (pairRows n).Nodup ∧ (pairRows n).toFinset = (Finset.univ : Finset (Fin n)).powersetCard 2 ∧
  ∀ t ∈ triples n, Local n t

/-- Checked once per order, the triple-to-pair table works for every old mask. -/
theorem corners (n base : Nat) (localTable : ∀ t ∈ triples n, Local n t)
    (q : List Nat) (hq : q ∈ triangleClauses n base) :
    corner n q ∈ family n base ∧ ∀ e ∈ (corner n q).powersetCard 2,
      ∃ i ∈ q, i < (pairRows n).length ∧ pairAt n i = e := by
  obtain ⟨⟨t,i⟩,hri,rfl⟩ := List.mem_map.mp hq
  obtain ⟨hp,hbit⟩ := List.mem_filter.mp hri
  have get : (triples n)[i]? = some t := List.mk_mem_zipIdx_iff_getElem?.mp hp
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp get
  have ht := localTable t (List.mem_of_getElem? get)
  have mem : asEdge n t ∈ family n base := by
    unfold family selected
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr (by simpa [tripleRows] using hi), hbit⟩,?_⟩
    simp [tripleRows, get]
  change corner n (faces n t) ∈ family n base ∧ ∀ e ∈ (corner n (faces n t)).powersetCard 2, _
  rw [ht.1]
  exact ⟨mem,ht.2⟩

def RegisteredMap (s : Stage) (r : Relabel) : Prop :=
  Function.Bijective (permFn s.vertices r.permutation) ∧
  relabel (permFn s.vertices r.permutation)
    (extend (family s.vertices s.base) (pairFamily s.vertices r.link)) =
      family (s.vertices+1) r.target

theorem assemble (s : Stage) (b : Basis s.vertices)
    (maps : ∀ r ∈ s.maps, RegisteredMap s r) : Registered s := by
  exact ⟨b.1,b.2.1,corners s.vertices s.base b.2.2,maps⟩

end FleetHelpers.RegistrationBasis
