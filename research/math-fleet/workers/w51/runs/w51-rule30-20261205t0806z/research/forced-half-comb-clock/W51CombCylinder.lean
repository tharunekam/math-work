import W51CombExact

namespace W51.CanonicalComb
open W51.Rule30Line

private theorem local_rule (u : Nat → Nat → Bool) (h : Law u) (t j : Nat) :
    u (t+1) j = rule (u t (j+1)) (u t j) (if j=0 then clock t else u t (j-1)) := by
  cases j with
  | zero => exact h.1 t
  | succ j => simpa using h.2 t j

theorem common_prefix (u v : Nat → Nat → Bool) (hu : Law u) (hv : Law v) (D : Nat)
    (eq : ∀ j<D, u 0 j=v 0 j) (t j : Nat) (inside : t+j<D) : u t j=v t j := by
  induction t generalizing j with
  | zero => exact eq j (by omega)
  | succ t ih =>
    cases j with
    | zero => rw [hu.1,hv.1,ih 0 (by omega),ih 1 (by omega)]
    | succ j => rw [hu.2,hv.2,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

private theorem perm (a b m e : Bool) (h : a≠b) : rule a m e ≠ rule b m e := by
  cases a <;> cases b <;> cases m <;> cases e <;> simp_all [rule]

theorem common_front (u v : Nat → Nat → Bool) (hu : Law u) (hv : Law v) (D : Nat)
    (eq : ∀ j<D, u 0 j=v 0 j) (diff : u 0 D≠v 0 D)
    (t j : Nat) (edge : t+j=D) : u t j≠v t j := by
  induction t generalizing j with
  | zero => simpa only [show j=D by omega] using diff
  | succ t ih =>
    rw [local_rule u hu,local_rule v hv,common_prefix u v hu hv D eq t j (by omega)]
    have close : (if j=0 then clock t else u t (j-1)) =
        (if j=0 then clock t else v t (j-1)) := by
      by_cases h : j=0
      · simp only [h,if_pos]
      · rw [if_neg h,if_neg h,common_prefix u v hu hv D eq t (j-1) (by omega)]
    rw [close]
    exact perm _ _ _ _ (ih (j+1) (by omega))

theorem endpoint_iff (u v : Nat → Nat → Bool) (hu : Law u) (hv : Law v) (D : Nat)
    (eq : ∀ j<D, u 0 j=v 0 j) : (u D 0=v D 0) ↔ u 0 D=v 0 D := by
  constructor
  · intro hit
    by_cases h : u 0 D=v 0 D
    · exact h
    · exact False.elim (common_front u v hu hv D eq h D 0 (by omega) hit)
  · intro last
    have longer (j : Nat) (hj : j<D+1) : u 0 j=v 0 j := by
      by_cases endpt : j=D
      · simpa only [endpt] using last
      · exact eq j (by omega)
    exact common_prefix u v hu hv (D+1) longer D 0 (by omega)

/-- At a black input tick, a first starter-bit mismatch reverses the witness.
Earlier head ticks agree and any later western tail is allowed. -/
theorem first_black_toggle (u v : Nat → Nat → Bool) (hu : Law u) (hv : Law v) (D : Nat)
    (eq : ∀ j<D, u 0 j=v 0 j) (diff : u 0 D≠v 0 D)
    (black : clock D=true) (safe : ∀ t<D, ¬ Hit v t) : FirstHit u D ↔ ¬Hit v D := by
  have ne := common_front u v hu hv D eq diff D 0 (by omega)
  have opposite : Hit u D ↔ ¬Hit v D := by
    unfold Hit
    cases a : u D 0 <;> cases b : v D 0 <;> cases h : clock (D+1) <;> simp_all
  constructor
  · intro first
    exact opposite.mp first.1
  · intro absent
    refine ⟨opposite.mpr absent,?_⟩
    intro t ht hit
    have at_t := common_prefix u v hu hv D eq t 0 (by omega)
    exact safe t ht ⟨hit.1,at_t.symm.trans hit.2⟩

/-- All rows on the stated initial cylinder share the earlier head readings.
The bit at its endpoint is exactly the remaining condition for a witness. -/
theorem cylinder (q : Nat) (u : Nat → Nat → Bool) (hu : Law u)
    (eq : ∀ j < 7*q+excess q, u 0 j=seed q j) :
    (∀ t < 7*q+excess q, ¬Hit u t) ∧ (Hit u (7*q+excess q) ↔ u 0 (7*q+excess q)=false) := by
  let T := 7*q+excess q
  let v := western (seed q)
  have hv : Law v := western_law _
  have common (j : Nat) (hj : j<T) : u 0 j=v 0 j := eq j hj
  have cert : FirstHit v T := exact_first q v hv (fun _ => rfl)
  have zero : v 0 T = false := by
    change decide (T<7*q ∧ T%7=0)=false
    exact decide_eq_false (by dsimp [T];omega)
  have endpt := endpoint_iff u v hu hv T common
  constructor
  · intro t ht hit
    have same := common_prefix u v hu hv T common t 0 (by omega)
    exact cert.2 t ht ⟨hit.1,same.symm.trans hit.2⟩
  · constructor
    · intro hit
      exact (endpt.mp (hit.2.trans cert.1.2.symm)).trans zero
    · intro blank
      have same := endpt.mpr (blank.trans zero.symm)
      exact ⟨cert.1.1,same.trans cert.1.2⟩

/-- The uniform collar needed to preserve the first hit is exactly 18 western
cells after the periodic part, with no conditions at greater depths. -/
theorem least_uniform_white_width (n : Nat) :
    (∀ q (u : Nat → Nat → Bool), Law u →
      (∀ j<7*q+n, u 0 j=seed q j) → FirstHit u (7*q+excess q)) ↔ 18≤n := by
  constructor
  · intro all
    by_cases large : 18≤n
    · exact large
    · have sharp : excess 202=17 := (sharp_excess 202).2.mpr (Or.inl (by decide))
      let T := 7*202+excess 202
      let r := fun j => if j=T then true else seed 202 j
      let u := western r
      have near (j : Nat) (hj : j<T) : u 0 j=seed 202 j := if_neg (by omega)
      have last : u 0 T=true := if_pos rfl
      have predicted := all 202 u (western_law r) (fun j hj => near j (by dsimp [T];omega))
      have must := (cylinder 202 u (western_law r) near).2.mp predicted.1
      have impossible : true=false := last.symm.trans must
      cases impossible
  · intro large q u hu init
    let T := 7*q+excess q
    have bounded : T<7*q+n := by have bd := (sharp_excess q).1;dsimp [T];omega
    have near (j : Nat) (hj : j<T) : u 0 j=seed q j := init j (by omega)
    obtain ⟨earlier,criterion⟩ := cylinder q u hu near
    have blank : seed q T=false := by
      unfold seed
      exact decide_eq_false (by dsimp [T];omega)
    exact ⟨criterion.mpr ((init T bounded).trans blank),earlier⟩

#print axioms endpoint_iff
#print axioms first_black_toggle
#print axioms cylinder
#print axioms least_uniform_white_width
end W51.CanonicalComb
