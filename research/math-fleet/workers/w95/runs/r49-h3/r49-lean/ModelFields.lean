import StateBase

namespace OMA.W95.SimplePart

theorem state_start (C : OMA.W95.SimplePart 167772161) : State C [] 1 1 3 := by
  have he : primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]

theorem state_over {C : OMA.W95.SimplePart 167772161} {rs : List ℕ} {n d l : ℕ}
    (s : State C rs n d l) (h : 2*d ≤ n) : False := by
  have hw := C.window.2
  let P := primesBelow C l
  let T := C.primes \ P
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hd : (∏ q ∈ T, q) * d = ∏ q ∈ C.primes, q := by
    rw [s.den]
    exact Finset.prod_sdiff hP
  have hn : (∏ q ∈ T, (q+1)) * n = ∏ q ∈ C.primes, (q+1) := by
    rw [s.num]
    exact Finset.prod_sdiff hP
  have hT : (∏ q ∈ T, q) ≤ ∏ q ∈ T, (q+1) :=
    Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have hb : 2 * (∏ q ∈ C.primes, q) ≤ ∏ q ∈ C.primes, (q+1) := by
    rw [← hd, ← hn]
    calc
      2 * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  omega

theorem prefix_stable {C : OMA.W95.SimplePart 167772161} {l h : ℕ}
    (hlh : l ≤ h) (hgap : ∀ q ∈ C.primes, l ≤ q → q < h → False) :
    primesBelow C l = primesBelow C h := by
  ext q
  simp only [primesBelow, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    by_contra! hge
    exact hgap q hq hge hlt

theorem state_stable {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (heq : primesBelow C l = primesBelow C h) : State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩

theorem state_step {C : OMA.W95.SimplePart 167772161} {rs n d l}
    (s : State C rs n d l) :
    State C (Phantom167.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl : l ∈ C.primes
  · left
    have fresh : l ∉ primesBelow C l := by simp [primesBelow]
    have next : primesBelow C (l+1) = insert l (primesBelow C l) := by
      ext q
      simp only [primesBelow, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hn⟩
        by_cases he : q = l
        · exact Or.inl he
        · exact Or.inr ⟨hq, by omega⟩
      · rintro (rfl | ⟨hq,hle⟩)
        · exact ⟨hl,by omega⟩
        · exact ⟨hq,by omega⟩
    have spec : ∀ q, q ∈ primesBelow C l ↔ q ∈ C.primes ∧ q < l :=
      fun _ => Finset.mem_filter
    have noRoot : l ∉ rs := by
      intro hr
      have hm : l ∈ rs.toFinset := List.mem_toFinset.mpr hr
      rw [s.rootset] at hm
      exact fresh (Finset.mem_filter.mp hm).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.nodup_append_comm.mpr
      simp [List.nodup_cons,noRoot,s.nodup.filter]
    · rw [next, C.roots_insert hl (primesBelow C l) spec, C.children_eq_roots hl (primesBelow C l) spec]
      ext q
      simp only [Phantom167.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
        decide_eq_true_eq, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
      have hm : q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
        rw [← s.rootset, List.mem_toFinset]
      rw [hm]
      have hdv : (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
      rw [hdv]
      tauto
    · rw [next, Finset.prod_insert fresh, s.num, Nat.mul_comm]
    · rw [next, Finset.prod_insert fresh, s.den, Nat.mul_comm]
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)

theorem prod_mem_subproducts (rs : List ℕ) (D : Finset ℕ) (hD : D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ Phantom167.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,Phantom167.subproducts]
  | cons r rest ih =>
    by_cases hr : r ∈ D
    · have hsub : D.erase r ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD (Finset.mem_of_mem_erase hq)
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (Finset.ne_of_mem_erase hq)
      rw [← Finset.mul_prod_erase D (fun q => q) hr]
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hsub))
    · have hsub : D ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD hq
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (fun he => hr (he ▸ hq))
      exact List.mem_append_left _ (ih _ hsub)

theorem state_advance {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ Phantom167.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ Phantom167.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*Phantom167.z^j*d0 := by
  classical
  by_cases hp : ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same : primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub : children 167772161 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => Finset.mem_filter)]
      exact Finset.filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t : ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn⟩
    exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))

end OMA.W95.SimplePart

#print axioms OMA.W95.SimplePart.state_start
#print axioms OMA.W95.SimplePart.state_over
#print axioms OMA.W95.SimplePart.state_step
#print axioms OMA.W95.SimplePart.state_advance
