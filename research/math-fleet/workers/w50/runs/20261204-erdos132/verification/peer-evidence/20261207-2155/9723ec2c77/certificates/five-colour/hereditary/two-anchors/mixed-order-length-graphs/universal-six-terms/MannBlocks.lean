import MannShort

/-! A zero relation can have proper vanishing subsums. Each fiber of the
predicted power map then has sum zero on its own. This is the form used by
short-relation determinant expansions and supports repeated terms. -/

open Finset
open scoped BigOperators Classical

namespace Erdos132.Mann

private theorem subtype_minimal {K I : Type*} [Field K] {v : I → K}
    (s : Finset I) (zs : (∑ i ∈ s, v i) = 0)
    (mins : ∀ q : Finset I, q ⊆ s → (∑ i ∈ q, v i) = 0 → q = ∅ ∨ q = s) :
    Minimal (fun i : s => v i.val) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa only [Finset.sum_coe_sort] using zs
  · intro q hq
    let emb : s ↪ I := Function.Embedding.subtype _
    have sub : q.map emb ⊆ s := by
      intro k hk
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hk
      exact w.property
    have z : (∑ k ∈ q.map emb, v k) = 0 := by simpa [Finset.sum_map, emb] using hq
    rcases mins _ sub z with empty | whole
    · left
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have mem : emb k ∈ q.map emb := Finset.mem_map.mpr ⟨k,hk,rfl⟩
      simpa [empty] using mem
    · right
      apply Finset.eq_univ_of_forall
      intro k
      have mem : k.val ∈ q.map emb := whole ▸ k.property
      obtain ⟨w,hw,eq⟩ := Finset.mem_map.mp mem
      have : w = k := Subtype.ext eq
      simpa [this] using hw

/-- Every power fiber of an arbitrary (possibly decomposable) zero-sum
relation vanishes. This is an exact substitute for enumerating a partition. -/
theorem vanishing_fibers {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} (hn : 0 < n) {z : K} (hz : IsPrimitiveRoot z n)
    (x : I → K) (roots : ∀ i, x i ^ n = 1) (a : I → ℚ)
    (t : ℕ) (theta : K) (s : Finset I) (len : s.card ≤ t)
    (zero : (∑ i ∈ s, (a i : K) * x i) = 0) :
    (∑ i ∈ s, if x i ^ primeProduct t = theta then (a i : K) * x i else 0) = 0 := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases minimal : ∀ q : Finset I, q ⊆ s → (∑ i ∈ q, (a i : K) * x i) = 0 →
        q = ∅ ∨ q = s
    · have m := subtype_minimal s zero minimal
      by_cases any : ∃ i ∈ s, x i ^ primeProduct t = theta
      · obtain ⟨j,hj,tag⟩ := any
        have allTag (i : I) (hi : i ∈ s) : x i ^ primeProduct t = theta := by
          have eq := ratio_order hn hz (fun k : s => x k.val) (fun k => roots k.val)
            (fun k => a k.val) m (show Fintype.card s ≤ t by simpa using len)
            ⟨i,hi⟩ ⟨j,hj⟩
          have nz : x j ≠ 0 := by intro e; simpa [e,hn.ne'] using roots j
          rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz)] at eq
          exact eq.trans tag
        calc
          _ = ∑ i ∈ s, (a i : K) * x i := Finset.sum_congr rfl fun i hi => if_pos (allTag i hi)
          _ = 0 := zero
      · apply Finset.sum_eq_zero
        intro i hi
        exact if_neg (fun eq => any ⟨i,hi,eq⟩)
    · push_neg at minimal
      obtain ⟨q, sub, zq, nonempty, proper⟩ := minimal
      have qlt : q ⊂ s := lt_of_le_of_ne sub proper
      have rsub : s \ q ⊆ s := Finset.sdiff_subset
      have rlt : s \ q ⊂ s := lt_of_le_of_ne rsub (by
        intro eq
        obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
        have bad : i ∈ s \ q := eq ▸ sub hi
        exact (Finset.mem_sdiff.mp bad).2 hi)
      have zr : (∑ i ∈ s \ q, (a i : K) * x i) = 0 := by
        simpa [zq,zero] using (Finset.sum_sdiff (f := fun i => (a i : K) * x i) sub)
      have a1 := ih q qlt ((Finset.card_le_card sub).trans len) zq
      have a2 := ih (s \ q) rlt ((Finset.card_le_card rsub).trans len) zr
      rw [← Finset.sum_sdiff sub, a1, a2, zero_add]

/-- Actual row sums agree separately on each powered tag, for possibly
different row sizes. The minus sign is a rational coefficient in the relation. -/
theorem row_sums {K I J : Type*} [Field K] [CharZero K] [Fintype I] [Fintype J]
    {n : ℕ} (hn : 0<n) {z : K} (hz : IsPrimitiveRoot z n)
    (L : I → K) (R : J → K) (lr : ∀ i,L i^n=1) (rr : ∀ j,R j^n=1)
    (h : (∑ i,L i)=∑ j,R j) (t : ℕ) (count : Fintype.card I+Fintype.card J≤t) (v : K) :
    (∑ i,if L i^primeProduct t=v then L i else 0) =
      ∑ j,if R j^primeProduct t=v then R j else 0 := by
  let x : I ⊕ J → K := Sum.elim L R
  let a : I ⊕ J → ℚ := Sum.elim (fun _ => 1) (fun _ => -1)
  have roots (i) : x i ^ n = 1 := by cases i with
    | inl k => exact lr k
    | inr k => exact rr k
  have eq : (∑ i, (a i : K) * x i) = 0 := by simp [a,x,Fintype.sum_sum_type,h]
  have fiber := vanishing_fibers hn hz x roots a t v univ (by simpa using count) eq
  have neg (j : J) : (if R j ^ primeProduct t = v then -R j else 0) =
      -(if R j ^ primeProduct t = v then R j else 0) := by split <;> simp_all
  simp only [a,x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Rat.cast_one,Rat.cast_neg,neg_one_mul,one_mul,neg,Finset.sum_neg_distrib] at fiber
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using fiber)

end Erdos132.Mann

#print axioms Erdos132.Mann.vanishing_fibers
#print axioms Erdos132.Mann.row_sums
