import ClassifierTwinsCover

namespace Cage70.Twins

open Orbit

private theorem count_transpose (M : Mat) :
    (∑ j, degree (fun i => M i j)) = ∑ i, degree (M i) := by
  simp only [degree_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 0 in
private theorem toOrigin : ∀ i : I, fwd (Fin.ofNat 48 (8 * i.val)) 0 = i := by
  decide +kernel

/- Send a minimum to 0. Since the other five terms contribute at most ten,
only the zeroth position can be below two. -/
set_option maxHeartbeats 0 in
private theorem baseAtZero (d : I → ℕ) (small : ∀ i, d i ≤ 2) (bound : 11 ≤ ∑ i, d i) :
    ((∑ i, d i) = 12 ∨ (∑ i, d i) = 11) ∧
    ∃ p : Equiv.Perm I, Allowed false p ∧
      ∀ i, d (p i) = (if (∑ j, d j) = 11 ∧ i = 0 then 1 else 2) := by
  obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  let p := perm (Fin.ofNat 48 (8 * x.val))
  have hp : Allowed false p := permitted (by simp)
  let a : I → ℕ := fun i => d (p i)
  have least (i : I) : a 0 ≤ a i := by
    have e : p 0 = x := toOrigin x
    change d (p 0) ≤ d (p i)
    rw [e]
    exact hx _ (Finset.mem_univ _)
  have top (i : I) : a i ≤ 2 := small _
  have eq : ∑ i, d i = (a 0 + a 1) + (a 2 + a 3) + (a 4 + a 5) :=
    (Equiv.sum_comp p d).symm.trans (sum_six a)
  have h0 := top 0
  have h1 := top 1
  have h2 := top 2
  have h3 := top 3
  have h4 := top 4
  have h5 := top 5
  have l1 := least 1
  have l2 := least 2
  have l3 := least 3
  have l4 := least 4
  have l5 := least 5
  refine ⟨by omega,p,hp,?_⟩
  intro i
  change a i = _
  by_cases e : i = 0
  · by_cases eleven : (∑ j, d j) = 11
    · rw [if_pos (And.intro eleven e), e]
      omega
    · rw [if_neg (fun h => eleven h.1), e]
      omega
  · rw [if_neg (fun h => e h.2)]
    have rest : a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 2 := by omega
    fin_cases i
    · exact (e rfl).elim
    · exact rest.1
    · exact rest.2.1
    · exact rest.2.2.1
    · exact rest.2.2.2.1
    · exact rest.2.2.2.2

set_option maxHeartbeats 0 in
theorem classify_unbased (b : Bool) {M : Mat}
    (row : ∀ i, degree (M i) ≤ 2)
    (col : ∀ j, degree (fun i => M i j) ≤ 2)
    (rs : ∀ i j k, j ≠ k → j.val / 2 = k.val / 2 → M i j = true → M i k = false)
    (cs : ∀ i k j, i ≠ k → i.val / 2 = k.val / 2 → M i j = true → M k j = false)
    (path : b = true → (∀ j, M 0 j = false) ∧ (∀ i, M i 0 = false) ∧ M 1 1 = false)
    (total : (if b then 8 else 11) ≤ ∑ i, degree (M i)) :
    ∃ (k : Fin 174) (p q : Equiv.Perm I) (t : Bool),
    b = decide (kind k = 10) ∧ Allowed b p ∧ Allowed b q ∧
      ∀ i j, (if t then M (p j) (q i) else M (p i) (q j)) = mask (seed k) i j := by
  cases b with
  | true =>
    obtain ⟨z₁,z₂,z₃⟩ := path rfl
    have h : Laws 10 M :=
      ⟨by decide,row,col,rs,cs,by simp,by simp,fun _ => ⟨z₁,z₂,z₃,total⟩⟩
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩ := classify h
    exact ⟨k,p,q,t,by simp [hk],hp,hq,eq⟩
  | false =>
    let n := ∑ i, degree (M i)
    obtain ⟨hn,u,hu,hu'⟩ := baseAtZero _ row total
    have ht : 11 ≤ ∑ j, degree (fun i => M i j) := by
      rw [count_transpose]; exact total
    obtain ⟨_,v,hv,hv'⟩ := baseAtZero (fun j => degree (fun i => M i j)) col ht
    rw [count_transpose] at hv'
    have ne : n ≠ 10 := by unfold n; omega
    have h : Laws n (changeLabels M u v) := by
      unfold changeLabels
      refine ⟨hn.imp_right .inl, fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, fun e => (ne e).elim⟩
      · rw [degree_perm]; exact row _
      · rw [degree_perm (fun k => M k (v j))]; exact col _
      · exact fun i j k neq sib => rs _ _ _ (v.injective.ne neq) (hv.1 _ _ sib)
      · exact fun i k j neq sib => cs _ _ _ (u.injective.ne neq) (hu.1 _ _ sib)
      · intro _ i
        rw [degree_perm]
        exact hu' i
      · intro e
        rw [degree_perm (fun k => M k (v 0)), hv' 0, if_pos (show (∑ i, degree (M i)) = 11 ∧ (0 : I) = 0 from ⟨e,rfl⟩)]
    obtain ⟨k,p,q,t,hk,hp,hq,eq⟩ := classify h
    have hp' : Allowed false p := hp.weaken (by simp)
    have hq' : Allowed false q := hq.weaken (by simp)
    exact ⟨k,p.trans u,q.trans v,t,by simp [hk,ne],hp'.trans hu,hq'.trans hv,eq⟩

end Cage70.Twins

#print axioms Cage70.Twins.classify_unbased
