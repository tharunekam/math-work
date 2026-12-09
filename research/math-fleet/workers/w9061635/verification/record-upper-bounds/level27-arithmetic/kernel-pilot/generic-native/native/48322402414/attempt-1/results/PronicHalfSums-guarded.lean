import PronicSubsetSum

namespace WilsonCRT
open Finset

/-- Residues of all subset sums from a half-list. The modulo operation at each
node keeps all the stored representatives inside the fundamental interval. -/
def halfSums (D : ℕ) (c : ℕ → ℕ) : List ℕ → List ℕ
  | [] => [0]
  | p::ps =>
    let rest := halfSums D c ps
    rest ++ rest.map (fun x => (c p+x)%D)

theorem subset_residue_mem_halfSums (D : ℕ) (c : ℕ → ℕ) (ps : List ℕ)
    (T : Finset ℕ) (sub : T ⊆ ps.toFinset) :
    (∑ q ∈ T,c q)%D ∈ halfSums D c ps := by
  classical
  induction ps generalizing T with
  | nil =>
    have empty : T=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      simpa using sub hp
    simp [empty,halfSums]
  | cons p ps ih =>
    by_cases hp : p∈T
    · have fits : T.erase p ⊆ ps.toFinset := by
        intro q hq
        have h := sub (Finset.mem_of_mem_erase hq)
        rw [List.toFinset_cons,Finset.mem_insert] at h
        exact h.resolve_left (Finset.mem_erase.mp hq).1
      have found := ih (T.erase p) fits
      have split : c p+(∑ q ∈ T.erase p,c q) = ∑ q ∈ T,c q := by
        rw [←Finset.sum_insert (Finset.notMem_erase p T),Finset.insert_erase hp]
      change _ ∈ halfSums D c ps ++ (halfSums D c ps).map _
      apply List.mem_append.mpr
      right
      apply List.mem_map.mpr
      refine ⟨(∑ q ∈ T.erase p,c q)%D,found,?_⟩
      rw [←split]
      simp [Nat.add_mod]
    · have fits : T ⊆ ps.toFinset := by
        intro q hq
        have h := sub hq
        rw [List.toFinset_cons,Finset.mem_insert] at h
        exact h.resolve_left fun eq => hp (eq ▸ hq)
      exact List.mem_append.mpr (Or.inl (ih T fits))

/-- Every consecutive-product root with m<D occurs as the modular sum of one
left and one right entry. The partition can be chosen for any convenient
balance of the two list lengths. -/
theorem pronic_root_half_pair (L R : List ℕ) (S : Finset ℕ)
    (cover : S ⊆ L.toFinset ∪ R.toFinset) (prime : ∀ p ∈ S,p.Prime)
    (c : ℕ → ℕ) (diagonal : ∀ p ∈ S,p ∣ c p+1)
    (off : ∀ p ∈ S,∀ q ∈ S,q≠p → p ∣ c q)
    {D m : ℕ} (value : D=∏ p ∈ S,p) (upper : m<D) (root : ∀ p ∈ S,p ∣ m*(m+1)) :
    ∃ x ∈ halfSums D c L, ∃ y ∈ halfSums D c R,m=(x+y)%D := by
  classical
  obtain ⟨T,sub,repr⟩ := pronic_root_subset_sum S prime c diagonal off (value ▸ upper) root
  let A := T∩L.toFinset
  let B := T\A
  have aT : A ⊆ T := Finset.inter_subset_left
  have aL : A ⊆ L.toFinset := Finset.inter_subset_right
  have bR : B ⊆ R.toFinset := by
    intro p hp
    obtain ⟨hT,notA⟩ := Finset.mem_sdiff.mp hp
    have h := Finset.mem_union.mp (cover (sub hT))
    exact h.resolve_left fun hL => notA (Finset.mem_inter.mpr ⟨hT,hL⟩)
  have parts : (∑ p ∈ B,c p)+(∑ p ∈ A,c p)=∑ p ∈ T,c p :=
    Finset.sum_sdiff aT
  refine ⟨(∑ p ∈ A,c p)%D,subset_residue_mem_halfSums D c L A aL,
    (∑ p ∈ B,c p)%D,subset_residue_mem_halfSums D c R B bR,?_⟩
  rw [←value,←parts,Nat.add_comm] at repr
  simpa [Nat.add_mod] using repr

#print axioms subset_residue_mem_halfSums
#print axioms pronic_root_half_pair
end WilsonCRT
#print "W9061635_GENERIC_AUDIT_9abf96142a92290d2d22d296e9643494"
#print axioms _root_.WilsonCRT.subset_residue_mem_halfSums
#print axioms _root_.WilsonCRT.pronic_root_half_pair
