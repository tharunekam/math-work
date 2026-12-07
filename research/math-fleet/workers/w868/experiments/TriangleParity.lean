import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000

namespace W868.TriangleParity
variable {T E : Type*} [DecidableEq T] [DecidableEq E]

def hit (face : T → Finset E) (a : Finset T) (e : E) : ZMod 2 :=
  ((a.filter (fun i => e ∈ face i)).card : ZMod 2)

theorem hit_injective (face : T → Finset E)
    (ind : ∀ s : Finset T, (∀ e, Even ((s.filter (fun i => e ∈ face i)).card)) → s = ∅) :
    Function.Injective (hit face) := by
  classical
  intro a b eq
  let d := (a \ b) ∪ (b \ a)
  have hd : d = ∅ := by
    apply ind
    intro e
    let A := a.filter (fun i => e ∈ face i)
    let B := b.filter (fun i => e ∈ face i)
    have ab : (A.card : ZMod 2) = (B.card : ZMod 2) := congrFun eq e
    have same : Even A.card ↔ Even B.card := by
      rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even, ab]
    have fil : d.filter (fun i => e ∈ face i) = (A \ B) ∪ (B \ A) := by
      ext i
      simp only [d,A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_sdiff]
      tauto
    have dis : Disjoint (A \ B) (B \ A) := by
      apply Finset.disjoint_left.mpr
      intro i hi hi'
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi').1
    have hA := Finset.card_sdiff_add_card_inter A B
    have hB := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at hB
    rw [fil, Finset.card_union_of_disjoint dis]
    simp only [Nat.even_iff] at same ⊢
    omega
  ext i
  have hh : i ∉ d := by simp [hd]
  simp only [d,Finset.mem_union,Finset.mem_sdiff] at hh
  tauto

omit [DecidableEq T] in
theorem weighted_zero (face : T → Finset E) (w : E → ZMod 2)
    (flat : ∀ i, ∑ e ∈ face i, w e = 0)
    (p : Finset T) (U : Finset E) (sub : ∀ i ∈ p, face i ⊆ U) :
    ∑ e ∈ U, hit face p e * w e = 0 := by
  classical
  calc
    _ = ∑ e ∈ U, ∑ i ∈ p, if e ∈ face i then w e else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rw [hit, ← Finset.sum_boole (fun i => e ∈ face i) p, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : e ∈ face i <;> simp [h]
    _ = ∑ i ∈ p, ∑ e ∈ U, if e ∈ face i then w e else 0 := Finset.sum_comm
    _ = ∑ i ∈ p, ∑ e ∈ face i, w e := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      have keep : U.filter (fun e => e ∈ face i) = face i := by
        ext e
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun he => ⟨sub i hi he, he⟩⟩
      rw [keep]
    _ = 0 := Finset.sum_eq_zero (fun i _ => flat i)

theorem strict_hall (face : T → Finset E)
    (inh : ∀ i, (face i).Nonempty)
    (ind : ∀ s : Finset T, (∀ e, Even ((s.filter (fun i => e ∈ face i)).card)) → s = ∅)
    (separate : ∀ i : T, ∀ e ∈ face i, ∃ w : E → ZMod 2, w e ≠ 0 ∧ ∀ i, ∑ y ∈ face i, w y = 0)
    (s : Finset T) (hs : s.Nonempty) : s.card < (s.biUnion face).card := by
  classical
  let U := s.biUnion face
  obtain ⟨a,ha⟩ := hs
  obtain ⟨e,he⟩ := inh a
  have heU : e ∈ U := Finset.mem_biUnion.mpr ⟨a,ha,he⟩
  obtain ⟨w,hw,hface⟩ := separate a e he
  let code (p : ↥s.powerset) (y : ↥U) := hit face p.val y.val
  have subset (p : ↥s.powerset) {i} (hi : i ∈ p.val) : i ∈ s :=
    Finset.mem_powerset.mp p.property hi
  have outside (p : ↥s.powerset) {x} (hx : x ∉ U) : hit face p.val x = 0 := by
    have z : p.val.filter (fun i => x ∈ face i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hp, hf⟩ := Finset.mem_filter.mp hi
      exact hx (Finset.mem_biUnion.mpr ⟨i,subset p hp,hf⟩)
    simp [hit,z]
  have inj : Function.Injective code := by
    intro p q eq
    apply Subtype.ext
    apply hit_injective face ind
    funext x
    by_cases hx : x ∈ U
    · exact congrFun eq ⟨x,hx⟩
    · rw [outside p hx,outside q hx]
  let point (y : ↥U) : ZMod 2 := if y.val = e then 1 else 0
  have miss : ¬ Function.Surjective code := by
    intro onto
    obtain ⟨p, ep⟩ := onto point
    have z := weighted_zero face w hface p.val U (fun i hi x hx =>
      Finset.mem_biUnion.mpr ⟨i,subset p hi,hx⟩)
    have val (x) (hx : x ∈ U) : hit face p.val x = if x = e then 1 else 0 :=
      congrFun ep ⟨x,hx⟩
    have tot : ∑ x ∈ U, hit face p.val x * w x = w e := by
      calc
        _ = ∑ x ∈ U, if x = e then w e else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [val x hx]
          by_cases h : x = e <;> simp [h]
        _ = w e := by simp [heU]
    exact hw (tot.symm.trans z)
  have card := Fintype.card_lt_of_injective_not_surjective code inj miss
  have powlt : 2 ^ s.card < 2 ^ U.card := by simpa using card
  by_contra h
  exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt h))) powlt

#print axioms W868.TriangleParity.hit_injective
#print axioms W868.TriangleParity.weighted_zero
#print axioms W868.TriangleParity.strict_hall
end W868.TriangleParity
