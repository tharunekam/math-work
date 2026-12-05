import FleetHelpers.IncidenceDegree
import FleetHelpers.DegreeCertificate

namespace FleetHelpers.CanonicalDegreeCuts

open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks FleetHelpers.LinkGeometry
open FleetHelpers.VertexDeletion FleetHelpers.VertexLinks FleetHelpers.MaximumDeletion
open FleetHelpers.IncidenceDegree FleetHelpers.DegreeCertificate
open Finset

theorem degree_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (π : α ≃ β) (F : Finset (Finset α)) (i : α) :
    degree (relabel π F) (π i) = degree F i := by
  have sub : (relabel π F).filter (fun e => π i ∈ e) =
      relabel π (F.filter (fun e => i ∈ e)) := by
    ext e
    constructor
    · intro he
      obtain ⟨hF,hi⟩ := mem_filter.mp he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hF
      obtain ⟨x,hx,eq⟩ := mem_image.mp hi
      have same := π.injective eq
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,same ▸ hx⟩,rfl⟩
    · intro he
      obtain ⟨a,ha,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨mem_image.mpr ⟨a,(mem_filter.mp ha).1,rfl⟩,
        mem_image.mpr ⟨i,(mem_filter.mp ha).2,rfl⟩⟩
  unfold degree
  rw [sub,relabel_card]

/-- Simultaneous normalized incidence bounds at every numerically labeled
vertex of an old canonical family. The newly added vertex has minimum degree. -/
theorem degree_link_bound {n : Nat} (v : Fin (n+1)) (π : Equiv.Perm (Fin n))
    (H : Finset (Finset (Fin (n+1)))) (uniform : H.IsUniform 3)
    (largest : ∀ w, (eraseVertex w H 3).card ≤ (eraseVertex v H 3).card)
    (base : Nat) (identified : relabel π (eraseVertex v H 3) = family n base)
    (triDistinct : (tripleRows n).Nodup) (pairDistinct : (pairRows n).Nodup)
    (pairTable : (pairRows n).toFinset = (Finset.univ : Finset (Fin n)).powersetCard 2)
    (u : Fin n) :
    (edgeLink v H).card - degreeCount (triples n).length base (star (triples n) u.val) ≤
      degreeCount (pairs n).length (pairMask (relabel π (edgeLink v H))) (star (pairs n) u.val) := by
  have old : degree (family n base) u = degree (eraseVertex v H 3) (π.symm u) := by
    rw [← identified]
    simpa using degree_relabel π (eraseVertex v H 3) (π.symm u)
  have link : degree (relabel π (edgeLink v H)) u = degree (edgeLink v H) (π.symm u) := by
    simpa using degree_relabel π (edgeLink v H) (π.symm u)
  have sub : relabel π (edgeLink v H) ⊆ (pairRows n).toFinset := by
    rw [pairTable]
    intro e he
    exact mem_powersetCard.mpr ⟨subset_univ _, (relabel_uniform π _ _ (link_uniform v H)) e he⟩
  have h := minimum_link_degree v (π.symm u) H uniform largest
  rw [← old,← link,triple_family_degree _ _ _ triDistinct,encoded_pair_degree _ _ sub pairDistinct] at h
  simpa only [degreeCount_eq_present] using h

#print axioms degree_link_bound
end FleetHelpers.CanonicalDegreeCuts
