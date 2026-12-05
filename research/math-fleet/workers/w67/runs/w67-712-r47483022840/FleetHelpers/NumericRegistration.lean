import FleetHelpers.MaskRenaming
import FleetHelpers.RegistrationBasis

namespace FleetHelpers.NumericRegistration

open FleetHelpers.LinkGeometry FleetHelpers.MaskFamilies FleetHelpers.MaskRenaming
open FleetHelpers.RegisteredLinks FleetHelpers.RegistrationBasis FleetHelpers.LinkCertificate
open FleetHelpers.LinkCases

def rows (dict : List (List Nat)) (mask : Nat) : List (List Nat) :=
  (present dict.length mask).map fun i => dict[i]?.getD []

def materialize (n : Nat) (r : List (List Nat)) : Finset (Finset (Fin n)) :=
  (r.map (asEdge n)).toFinset

private theorem decode (n : Nat) (dict : List (List Nat)) (mask : Nat) :
    selected ∅ (dict.map (asEdge n)) mask = materialize n (rows dict mask) := by
  unfold selected materialize rows
  simp only [List.length_map, List.map_map, Function.comp_def]
  apply congrArg List.toFinset
  apply List.map_congr_left
  intro i hi
  have h : i < dict.length := List.mem_range.mp (List.mem_filter.mp hi).1
  simp [h]

private theorem transport {n m : Nat} (old : List (List Nat))
    (f : Finset (Fin n) → Finset (Fin m)) (g : List Nat → List Nat)
    (agrees : ∀ t ∈ old, f (asEdge n t) = asEdge m (g t)) :
    (materialize n old).image f = materialize m (old.map g) := by
  ext e
  simp only [materialize, Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨g t,⟨t,ht,rfl⟩,(agrees t ht).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨asEdge n t,⟨t,ht,rfl⟩,agrees t ht⟩

private theorem lift_edge (n : Nat) (t : List Nat) (h : ∀ i ∈ t, i < n) :
    (asEdge n t).image Fin.castSucc = asEdge (n+1) t := by
  ext x
  simp only [asEdge, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact hi
  · intro hx
    let i : Fin n := ⟨x.val,h x.val hx⟩
    exact ⟨i,hx,Fin.ext rfl⟩

private theorem new_edge (n : Nat) (t : List Nat) (h : ∀ i ∈ t, i < n) :
    insert (Fin.last n) ((asEdge n t).image Fin.castSucc) = asEdge (n+1) (t ++ [n]) := by
  rw [lift_edge n t h]
  ext x
  simp [asEdge, Fin.ext_iff, or_comm]

def sourceRows (n base link : Nat) : List (List Nat) :=
  rows (triples n) base ++ (rows (pairs n) link).map (fun t => t ++ [n])

def Bounded (n : Nat) (r : List (List Nat)) : Prop :=
  ∀ t ∈ r, ∀ i ∈ t, i < n

instance (n : Nat) (r : List (List Nat)) : Decidable (Bounded n r) := by
  unfold Bounded
  infer_instance

/-- Ground checks compare only natural triples and masks. All dependent finite
sets are interpreted using the structural theorems above. -/
def Coherent (n base link target : Nat) (p : List Nat) : Prop :=
  Bounded n (rows (triples n) base) ∧ Bounded n (rows (pairs n) link) ∧
  Bounded (n+1) (sourceRows n base link) ∧
  ((sourceRows n base link).map (rename p)).Perm (rows (triples (n+1)) target)

instance (n b l t : Nat) (p : List Nat) : Decidable (Coherent n b l t p) := by
  unfold Coherent
  infer_instance

theorem reflect (s : Stage) (r : Relabel)
    (hp : r.permutation.Perm (List.range (s.vertices+1)))
    (bij : Function.Bijective (permFn s.vertices r.permutation))
    (ok : Coherent s.vertices s.base r.link r.target r.permutation) :
    RegisteredMap s r := by
  let n := s.vertices
  obtain ⟨hb,hl,hs,per⟩ := ok
  refine ⟨bij,?_⟩
  change relabel (permFn n r.permutation)
    (extend (selected ∅ ((triples n).map (asEdge n)) s.base)
      (selected ∅ ((pairs n).map (asEdge n)) r.link)) =
    selected ∅ ((triples (n+1)).map (asEdge (n+1))) r.target
  rw [decode,decode,decode]
  have lift := transport (rows (triples n) s.base) (fun e => e.image Fin.castSucc) id
    (fun t ht => lift_edge n t (hb t ht))
  have add := transport (rows (pairs n) r.link) (fun e => insert (Fin.last n) (e.image Fin.castSucc))
    (fun t => t ++ [n]) (fun t ht => new_edge n t (hl t ht))
  have extensional :
      extend (materialize n (rows (triples n) s.base)) (materialize n (rows (pairs n) r.link)) =
      materialize (n+1) (sourceRows n s.base r.link) := by
    unfold extend relabel
    rw [lift,add]
    simp [sourceRows,materialize]
  rw [extensional]
  unfold relabel
  rw [transport (sourceRows n s.base r.link) (fun e => e.image (permFn n r.permutation))
    (rename r.permutation) (fun t ht => image_asEdge n r.permutation t hp (hs t ht))]
  ext e
  exact (List.mem_toFinset.trans ((per.map (asEdge (n+1))).mem_iff)).trans List.mem_toFinset.symm

#print axioms reflect
end FleetHelpers.NumericRegistration
