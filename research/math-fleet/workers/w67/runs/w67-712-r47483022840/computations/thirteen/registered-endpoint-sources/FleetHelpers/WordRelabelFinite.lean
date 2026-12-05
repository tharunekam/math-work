import FleetHelpers.WordRelabelBounds
import FleetHelpers.WordFamilyCheck
import FleetHelpers.NumericRegistrationDerive

namespace FleetHelpers.WordRelabelFinite

open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks
open FleetHelpers.NumericRegistration FleetHelpers.WordRelabel
open FleetHelpers.CoreDegreeFrontier

/-- Decode observable mask bits to the existing registered Finset representation. -/
private theorem selected_active (n : Nat) (d : List (List Nat)) (m : Nat) :
    selected ∅ (d.map (asEdge n)) m = materialize n (active d m) := by
  ext e
  simp only [selected,materialize,List.mem_toFinset,List.mem_map,List.length_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have hb : i < d.length := List.mem_range.mp (List.mem_filter.mp hi).1
    have read : (d.map (asEdge n))[i]?.getD ∅ = asEdge n d[i] := by simp [hb]
    exact ⟨d[i],mem_active.mpr ⟨i,List.getElem?_eq_getElem hb,(List.mem_filter.mp hi).2⟩,
      read.symm.trans he⟩
  · rintro ⟨t,ht,he⟩
    obtain ⟨i,hi,hm⟩ := mem_active.mp ht
    have hb := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hb,hm⟩,?_⟩
    simpa [List.getElem?_map,hi] using he

private theorem same_materialization (n : Nat) {a b : List (List Nat)}
    (same : signature a = signature b) : materialize n a = materialize n b := by
  have incl : ∀ {x y : List (List Nat)}, signature x = signature y →
      ∀ {e : Finset (Fin n)}, e ∈ materialize n x → e ∈ materialize n y := by
    intro x y h e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    obtain ⟨u,hu,agree⟩ := matched_edge h ht
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨u,hu,?_⟩
    ext i
    simp only [asEdge,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (agree i.val).symm
  ext e
  exact ⟨incl same,incl same.symm⟩

private theorem push_rows {n m : Nat} (rows : List (List Nat))
    (f : Finset (Fin n) → Finset (Fin m)) (g : List Nat → List Nat)
    (commutes : ∀ t ∈ rows, f (asEdge n t) = asEdge m (g t)) :
    (materialize n rows).image f = materialize m (rows.map g) := by
  ext e
  simp only [materialize,Finset.mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨g t,⟨t,ht,rfl⟩,(commutes t ht).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨asEdge n t,⟨t,ht,rfl⟩,commutes t ht⟩

private theorem lift_edge (n : Nat) (t : List Nat) (bounds : ∀ i ∈ t, i < n) :
    (asEdge n t).image Fin.castSucc = asEdge (n+1) t := by
  ext v
  simp only [asEdge,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact hu
  · intro hv
    exact ⟨⟨v.val,bounds v.val hv⟩,hv,Fin.ext rfl⟩

private theorem adjoin_edge (n : Nat) (t : List Nat) (bounds : ∀ i ∈ t, i < n) :
    insert (Fin.last n) ((asEdge n t).image Fin.castSucc) = asEdge (n+1) (t ++ [n]) := by
  rw [lift_edge n t bounds]
  ext v
  simp [asEdge,Fin.ext_iff,or_comm]

private theorem word_image (n w : Nat) (t : List Nat)
    (hp : (permutation (n+1) w).Perm (List.range (n+1))) (bounds : ∀ i ∈ t, i < n+1) :
    (asEdge (n+1) t).image (permFn n (permutation (n+1) w)) =
      asEdge (n+1) (t.map (digit w)) := by
  rw [FleetHelpers.MaskRenaming.image_asEdge n (permutation (n+1) w) t hp bounds]
  ext v
  simp only [asEdge,Finset.mem_filter,Finset.mem_univ,true_and,
    FleetHelpers.MaskRenaming.mem_rename,List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(lookup_word (n+1) w i (bounds i hi)).symm.trans he⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,(lookup_word (n+1) w i (bounds i hi)).trans he⟩

/-- The native hexadecimal vertex word is an actual bijective relabeling
of the registered one-vertex extension to its target representative. -/
theorem registered_relabel (n base link target w : Nat) (ok : check n base link target w = true) :
    Function.Bijective (permFn n (permutation (n+1) w)) ∧
    relabel (permFn n (permutation (n+1) w))
      (extend (family n base) (pairFamily n link)) = family (n+1) target := by
  obtain ⟨permBits,graphBits⟩ := Bool.and_eq_true_iff.mp ok
  have hp : (permutation (n+1) w).Perm (List.range (n+1)) := of_decide_eq_true permBits
  refine ⟨permFn_bijective n _ hp,?_⟩
  change relabel _ (extend (selected ∅ ((triples n).map (asEdge n)) base)
    (selected ∅ ((pairs n).map (asEdge n)) link)) =
    selected ∅ ((triples (n+1)).map (asEdge (n+1))) target
  rw [selected_active,selected_active,selected_active]
  let a := active (triples n) base
  let b := active (pairs n) link
  have lifted := push_rows a (fun e => e.image Fin.castSucc) id
    (fun t ht => lift_edge n t (triple_bounded ht))
  have added := push_rows b (fun e => insert (Fin.last n) (e.image Fin.castSucc))
    (fun t => t ++ [n]) (fun t ht => adjoin_edge n t (pair_bounded ht))
  have extensional : extend (materialize n a) (materialize n b) =
      materialize (n+1) (extendRows n a b) := by
    unfold extend relabel
    rw [lifted,added]
    simp [extendRows,materialize]
  rw [extensional]
  unfold relabel
  rw [push_rows (extendRows n a b) (fun e => e.image (permFn n (permutation (n+1) w)))
    (fun t => t.map (digit w)) (fun t ht => word_image n w t hp (extend_bounded ht))]
  exact same_materialization _ (of_decide_eq_true graphBits)

#print axioms registered_relabel

/-- A checked same-order permutation word gives an actual equivalence of
the complete finite hypergraphs, including both edge inclusions. -/
theorem family_transport (n source target w : Nat) (ok : familyCheck n source target w = true) :
    ∃ π : Equiv.Perm (Fin (n+1)),
      relabel π (family (n+1) source) = family (n+1) target := by
  obtain ⟨permBits,graphBits⟩ := Bool.and_eq_true_iff.mp ok
  have hp : (permutation (n+1) w).Perm (List.range (n+1)) := of_decide_eq_true permBits
  let π := Equiv.ofBijective (permFn n (permutation (n+1) w)) (permFn_bijective n _ hp)
  refine ⟨π,?_⟩
  change relabel (permFn n (permutation (n+1) w))
    (selected ∅ ((triples (n+1)).map (asEdge (n+1))) source) =
    selected ∅ ((triples (n+1)).map (asEdge (n+1))) target
  rw [selected_active,selected_active]
  unfold relabel
  rw [push_rows (active (triples (n+1)) source)
    (fun e => e.image (permFn n (permutation (n+1) w))) (fun t => t.map (digit w))
    (fun t ht => word_image n w t hp (triple_bounded ht))]
  exact same_materialization _ (of_decide_eq_true graphBits)

#print axioms family_transport
end FleetHelpers.WordRelabelFinite
