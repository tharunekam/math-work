import TwinsPath

/-! # The only identifications in one color of the paired trees -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

variable {R : Inc} {x z : V} {short : Bool}
  {t : Branches R x} {u : Branches (dual R) z}

theorem link_second (t : Branches R x) (j : Fin 6) : linked R x (t.b j) :=
  ⟨(t.root j).symm, t.a (up j), t.first _, t.second _⟩

theorem link_third (u : Branches (dual R) z) (k : Fin 12) :
    linked R (u.a (up (down k))) (u.c k) :=
  ⟨u.diff _ _, u.b (down k), u.second _, u.third _⟩

theorem cross_eq (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) (j : Fin 6) (k : Fin 12) :
    t.b j = u.c k ↔ short = true ∧ j = 0 ∧ k = 0 := by
  constructor
  · intro eq
    have link := link_third u k
    rw [← eq] at link
    have bad : ¬ (short = false ∨ up (down k) ≠ 0) := by
      intro alt
      have rev : linked R (t.b j) (u.a (up (down k))) := by
        obtain ⟨ne,l,p,q⟩ := link
        exact ⟨ne.symm,l,q,p⟩
      exact (rem _ alt).2.2 _ ⟨link_second t j, rev⟩
    have hs : short = true := by
      cases short
      · exact (bad (Or.inl rfl)).elim
      · rfl
    have hu : up (down k) = 0 := by by_contra ne; exact bad (Or.inr ne)
    rw [hu] at link
    have near : x ≠ u.a 0 := (near_forbidden e (u.first 0)).1
    have first : linked R (u.a 0) (t.b 0) := by
      rw [ov hs]
      exact link_third u 0
    have bj := h.sq x (u.a 0) (t.b j) (t.b 0) near (link_second t j) link
      (link_second t 0) first
    exact ⟨hs, t.bi bj, u.ci (eq.symm.trans (bj.trans (ov hs)))⟩
  · rintro ⟨hs,rfl,rfl⟩
    exact ov hs

abbrev Code := Unit ⊕ Fin 3 ⊕ Fin 6 ⊕ Fin 12

def label (short : Bool) : Code → V
  | .inl _ => 0
  | .inr (.inl i) => Fin.ofNat 35 (1 + i.val)
  | .inr (.inr (.inl j)) => Fin.ofNat 35 (4 + j.val)
  | .inr (.inr (.inr k)) => leaf short k

def value (t : Branches R x) (u : Branches (dual R) z) : Code → V
  | .inl _ => x
  | .inr (.inl i) => u.a i
  | .inr (.inr (.inl j)) => t.b j
  | .inr (.inr (.inr k)) => u.c k

def same (short : Bool) : Code → Code → Bool
  | .inl _, .inl _ => true
  | .inr (.inl i), .inr (.inl j) => decide (i = j)
  | .inr (.inr (.inl i)), .inr (.inr (.inl j)) => decide (i = j)
  | .inr (.inr (.inr i)), .inr (.inr (.inr j)) => decide (i = j)
  | .inr (.inr (.inl j)), .inr (.inr (.inr k)) => decide (short = true ∧ j = 0 ∧ k = 0)
  | .inr (.inr (.inr k)), .inr (.inr (.inl j)) => decide (short = true ∧ j = 0 ∧ k = 0)
  | _, _ => false

set_option maxHeartbeats 1000000 in
theorem labels_agree : ∀ short a b, label short a = label short b ↔ same short a b = true := by
  decide +kernel

theorem values_agree (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (rem : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i))
    (ov : short = true → t.b 0 = u.c 0) (a b : Code) :
    value t u a = value t u b ↔ same short a b = true := by
  have xa (i) : x ≠ u.a i := (near_forbidden e (u.first i)).1
  have xc (k) : x ≠ u.c k := by
    intro eq
    have l := link_third u k
    rw [← eq] at l
    obtain ⟨ne,q,p,qx⟩ := l
    exact (near_forbidden e (u.first (up (down k)))).2 ⟨ne.symm,q,qx,p⟩
  have ab (i j) : u.a i ≠ t.b j := by
    intro eq
    have l := link_second t j
    rw [← eq] at l
    exact (near_forbidden e (u.first i)).2 l
  have truth (P : Prop) [Decidable P] : P ↔ decide P = true := ⟨fun h => decide_eq_true h,of_decide_eq_true⟩
  have no {i j : V} (ne : i ≠ j) : i = j ↔ false = true :=
    ⟨fun he => (ne he).elim, fun he => (Bool.false_ne_true he).elim⟩
  rcases a with _ | i | j | k <;> rcases b with _ | r | s | w
  · exact iff_of_true rfl rfl
  · exact no (xa r)
  · exact no (t.root s).symm
  · exact no (xc w)
  · exact no (xa i).symm
  · exact u.ai.eq_iff.trans (truth _)
  · exact no (ab i s)
  · exact no (u.diff i w)
  · exact no (t.root j)
  · exact no (ab r j).symm
  · exact t.bi.eq_iff.trans (truth _)
  · exact (cross_eq h e rem ov j w).trans (truth _)
  · exact no (xc k).symm
  · exact no (u.diff r k).symm
  · exact eq_comm.trans ((cross_eq h e rem ov s k).trans (truth _))
  · exact u.ci.eq_iff.trans (truth _)

end Cage70.Twins

#print axioms Cage70.Twins.cross_eq
#print axioms Cage70.Twins.labels_agree
#print axioms Cage70.Twins.values_agree
