module
prelude
public import HarmonicSignedRows
public import GapWindowHits
public import Init.Data.List.Nat.Range

@[expose] public section
namespace Erdos41.SignedGapCapacity

abbrev Pair := Nat × Nat

/-- Common one-sided capacity for variable numbers of row entries, with both
positive slots sorted and equal slots permitted. A negative entry lies above
the larger positive and below or at their sum. -/
theorem pack (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (pairs : List Pair) (nd : pairs.Nodup) (H : Nat)
    (n : Pair → Nat) (z : Pair → Nat → Nat)
    (legal : ∀ p ∈ pairs, P p.1 ∧ P p.2 ∧ p.1≤p.2)
    (windows : ∀ p ∈ pairs, ∀ t, t<n p →
      P (z p t) ∧ p.2<z p t ∧ z p t≤p.1+p.2 ∧ p.1+p.2-z p t<H)
    (separate : ∀ p ∈ pairs, ∀ t u, t<n p → u<n p → z p t=z p u → t=u) :
    (pairs.map n).sum ≤ H := by
  let code (p : Pair) (t : Nat) := p.1+p.2-z p t
  let codes (p : Pair) := (List.range (n p)).map (code p)
  have unique (p q : Pair) (hp : p∈pairs) (hq : q∈pairs) (t u : Nat)
      (ht : t<n p) (hu : u<n q) (eqc : code p t = code q u) :
      p=q ∧ t=u := by
    obtain ⟨px,py,po⟩ := legal p hp
    obtain ⟨qx,qy,qo⟩ := legal q hq
    obtain ⟨pz,pyz,ple,_⟩ := windows p hp t ht
    obtain ⟨qz,qyz,qle,_⟩ := windows q hq u hu
    let r : HarmonicSignedRows.Row := ⟨p.1,p.2,z p t⟩
    let s : HarmonicSignedRows.Row := ⟨q.1,q.2,z q u⟩
    have hr : r.valid P := ⟨px,py,pz,po,by dsimp [r]; omega,by dsimp [r]; omega⟩
    have hs : s.valid P := ⟨qx,qy,qz,qo,by dsimp [s]; omega,by dsimp [s]; omega⟩
    have value : r.value=s.value := by
      dsimp [HarmonicSignedRows.Row.value,r,s]
      dsimp [code] at eqc
      omega
    have he := HarmonicSignedRows.all_orientations_injective P uniq r s hr hs value
    have hx : p.1=q.1 := congrArg HarmonicSignedRows.Row.a he
    have hy : p.2=q.2 := congrArg HarmonicSignedRows.Row.b he
    have hz : z p t=z q u := congrArg HarmonicSignedRows.Row.c he
    have pq : p=q := Prod.ext hx hy
    subst q
    exact ⟨rfl,separate p hp t u ht hu hz⟩
  have clean : (pairs.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro p hp
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.nodup_range (n := n p))
      intro t u ht hu ne eqc
      exact ne (unique p p hp hp t u (List.mem_range.mp ht) (List.mem_range.mp hu) eqc).2
    · apply List.Pairwise.imp_of_mem _ nd
      intro p q hp hq ne x hx y hy eqc
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
      exact ne (unique p q hp hq t u (List.mem_range.mp ht) (List.mem_range.mp hu) eqc).1
  have covered : pairs.flatMap codes ⊆ List.range H := by
    intro x hx
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact List.mem_range.mpr (windows p hp t (List.mem_range.mp ht)).2.2.2
  simpa only [List.length_flatMap,codes,List.length_map,List.length_range] using
    clean.length_le_of_subset covered

/-- Every crossing of an interval supplies floor(H/B) negative entries, all
charged simultaneously across the finite list of positive pairs. -/
theorem of_gap_bounds (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (a : Nat → Nat) (support : ∀ j, P (a j))
    (pairs : List Pair) (nd : pairs.Nodup) (H : Nat)
    (B lo steps : Pair → Nat)
    (legal : ∀ p ∈ pairs, P p.1 ∧ P p.2 ∧ p.1≤p.2 ∧ H≤p.1)
    (cross : ∀ p ∈ pairs, 0<B p ∧ a (lo p)≤p.1+p.2-H ∧ p.1+p.2≤a (lo p+steps p))
    (gap : ∀ p ∈ pairs, ∀ i, lo p≤i → i<lo p+steps p → a (i+1)≤a i+B p) :
    (pairs.map (fun p => H/B p)).sum ≤ H := by
  let n (p : Pair) := H/B p
  have hits (p : Pair) (hp : p∈pairs) :=
    GapWindowHits.disjoint_hits a (lo p) (steps p) (B p) (p.1+p.2-H) (n p)
      (cross p hp).2.1
      (by
        have b : n p * B p ≤ H := Nat.div_mul_le_self H (B p)
        have l := (legal p hp).2.2.2
        have r := (cross p hp).2.2
        omega)
      (cross p hp).1 (gap p hp)
  let entry (p : Pair) (t : Nat) : Nat :=
    if hp : p∈pairs then
      if ht : t<n p then a ((hits p hp).choose ⟨t,ht⟩) else 0
    else 0
  apply pack P uniq pairs nd H n entry
  · intro p hp
    exact ⟨(legal p hp).1,(legal p hp).2.1,(legal p hp).2.2.1⟩
  · intro p hp t ht
    obtain ⟨_,_,lower,upper⟩ := (hits p hp).choose_spec.1 ⟨t,ht⟩
    dsimp only at lower upper
    have b : n p * B p ≤ H := Nat.div_mul_le_self H (B p)
    have m := Nat.mul_le_mul_right (B p) (show t+1≤n p by omega)
    have l := (legal p hp).2.2.2
    simp only [entry,dif_pos hp,dif_pos ht]
    exact ⟨support _,by omega,by omega,by omega⟩
  · intro p hp t u ht hu he
    simp only [entry,dif_pos hp,dif_pos ht,dif_pos hu] at he
    by_cases lt : t<u
    · have bad := (hits p hp).choose_spec.2 ⟨t,ht⟩ ⟨u,hu⟩ lt
      omega
    by_cases gt : u<t
    · have bad := (hits p hp).choose_spec.2 ⟨u,hu⟩ ⟨t,ht⟩ gt
      omega
    omega

end Erdos41.SignedGapCapacity
#print axioms Erdos41.SignedGapCapacity.pack
#print axioms Erdos41.SignedGapCapacity.of_gap_bounds

