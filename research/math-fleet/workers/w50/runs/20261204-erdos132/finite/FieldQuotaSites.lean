import FieldQuota
import ExtensionAnchors
import Mathlib.Data.List.Dedup
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.FieldQuota
open Finset
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def selectedWords {ι : Type*} (sites : Finset ι) (word : ι → Nat)
    (allowed : List Nat) : List Nat :=
  (allowed.filter (fun w => decide (w∈sites.image word))).dedup

theorem selected_sublist {ι : Type*} (sites : Finset ι) (word : ι → Nat) (allowed : List Nat) :
    (selectedWords sites word allowed).Sublist allowed :=
  (List.dedup_sublist _).trans List.filter_sublist

theorem mem_selected {ι : Type*} {sites : Finset ι} {word : ι → Nat} {allowed : List Nat}
    (covers : ∀ i∈sites, word i∈allowed) {w : Nat} :
    w∈selectedWords sites word allowed ↔ w∈sites.image word := by
  classical
  simp only [selectedWords,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact ⟨e ▸ covers i hi,h⟩

theorem selected_length {ι : Type*} (sites : Finset ι) (word : ι → Nat) {allowed : List Nat}
    (inj : Set.InjOn word (sites : Set ι)) (covers : ∀ i∈sites, word i∈allowed) :
    (selectedWords sites word allowed).length=sites.card := by
  classical
  let ws := selectedWords sites word allowed
  have nd : ws.Nodup := List.nodup_dedup _
  have eq : ws.toFinset=sites.image word := by
    ext w
    simpa only [List.mem_toFinset] using (mem_selected covers (w:=w))
  calc
    _ = ws.toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ = (sites.image word).card := congrArg Finset.card eq
    _ = sites.card := card_image_of_injOn inj

/-- The actual three anchor labels of a site determine it, regardless of
which triples were used by the enumeration to recognize its word. -/
theorem word_injective (sites : Finset Plane) (word : Plane → Nat) (a b c : Plane)
    (noncol : ExtensionAnchors.det a b c≠0)
    (decode : ∀ p∈sites, ∀ q∈sites, word p=word q →
      sqDist p a=sqDist q a ∧ sqDist p b=sqDist q b ∧ sqDist p c=sqDist q c) :
    Set.InjOn word (sites : Set Plane) := by
  intro p hp q hq same
  obtain ⟨ea,eb,ec⟩ := decode p hp q hq same
  calc
    p = _ := ExtensionAnchors.reconstruct_actual p a b c noncol
    _ = ExtensionAnchors.reconstruct a b c (sqDist q a) (sqDist q b) (sqDist q c) := by rw [ea,eb,ec]
    _ = q := (ExtensionAnchors.reconstruct_actual q a b c noncol).symm

theorem not_longer_self (r : Root) (w : Nat) : longer r (w,w)≠true := by
  intro h
  rcases e : r.anchor with ⟨a,b,c⟩
  simp only [longer,e,sub_self,mul_zero,zero_mul,sub_zero,add_zero,decide_eq_true_eq] at h <;> omega

/-- An admissible set of actual exterior sites realizes two distinct endpoints
of a listed strict long-pair witness. No enumeration order is imposed on the sites. -/
theorem long_pair_of_sites {ι : Type*} (sites : Finset ι) (word : ι → Nat)
    {r : Root} {g : RadiusClass} (checked : r.check=true) (group : g∈r.groups)
    (covers : ∀ i∈sites, word i∈g.stars) (inj : Set.InjOn word (sites : Set ι))
    (count : sites.card=11-r.size)
    (quota : admissible r (selectedWords sites word g.stars)=true) :
    ∃ i∈sites, ∃ j∈sites, i≠j ∧ longer r (word i,word j)=true := by
  have size := (selected_length sites word inj covers).trans count
  obtain ⟨⟨u,v⟩,_,hu,hv,h⟩ := longer_hit checked group (selected_sublist sites word g.stars) size quota
  obtain ⟨i,hi,iu⟩ := mem_image.mp ((mem_selected covers).mp hu)
  obtain ⟨j,hj,jv⟩ := mem_image.mp ((mem_selected covers).mp hv)
  change word i = u at iu
  change word j = v at jv
  rw [←iu,←jv] at h
  refine ⟨i,hi,j,hj,?_,h⟩
  intro eq
  subst j
  exact not_longer_self r _ h

end Erdos132.FieldQuota

#print axioms Erdos132.FieldQuota.selected_length
#print axioms Erdos132.FieldQuota.word_injective
#print axioms Erdos132.FieldQuota.long_pair_of_sites
