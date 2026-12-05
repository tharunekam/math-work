import XorArithmetic

/-! Finite homogeneous spectra, after @ordinarybob's construction on the Erickson desk. -/
namespace EricksonSevenFinite

structure Modes where
  aa : Nat
  atail : Nat
  bb : Nat
  btail : Nat
  dd : Nat
  dtail : Nat
  ab : Nat
  ad : Nat
  bd : Nat
  deriving DecidableEq

def pick (k n : Nat) : Nat := if k=0 then 0 else if k=1 then min n 1 else n

def mass (w : Modes) (a b d : Nat) : Nat :=
  1 + pick w.aa (a*(a-1)/2) + pick w.atail a + pick w.bb (b*(b-1)/2) + pick w.btail b +
    pick w.dd (d*(d-1)/2) + pick w.dtail d + pick w.ab (a*b) + pick w.ad (a*d) + pick w.bd (b*d)

structure Template where
  a : Nat
  b : Nat
  d : Nat
  modes : Modes

def Fits (w : Template) (c m : Nat) : Prop :=
  w.a+w.b+w.d ≤ 2*c ∧ mass w.modes w.a w.b w.d = c ∧
    ∀ x ≤ w.a, ∀ y ≤ w.b, ∀ z ≤ w.d, mass w.modes x y z ≠ m

def Covered (c mask : Nat) : Prop :=
  ∀ m, mask.testBit m = true → ∃ w : Template, Fits w c m

def check (w : Template) (c mask : Nat) : Bool :=
  decide (w.a+w.b+w.d ≤ 2*c ∧ mass w.modes w.a w.b w.d = c) &&
    (List.range (w.a+1)).all (fun x => (List.range (w.b+1)).all (fun y =>
      (List.range (w.d+1)).all (fun z => !(mask.testBit (mass w.modes x y z)))))

theorem checked {w : Template} {c mask : Nat} (h : check w c mask = true) : Covered c mask := by
  intro m hm
  unfold check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h₁,h₂⟩ := h
  obtain ⟨hn,hc⟩ := of_decide_eq_true h₁
  refine ⟨w,hn,hc,?_⟩
  intro x hx y hy z hz eq
  have u := List.all_eq_true.mp h₂ x (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u y (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp v z (List.mem_range.mpr (by omega))
  simp [eq,hm] at t

theorem union {c a b : Nat} (ha : Covered c a) (hb : Covered c b) : Covered c (a ||| b) := by
  intro m h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha m) (hb m)

theorem empty (c : Nat) : Covered c 0 := by
  intro m hm
  simp at hm

structure Row where
  c : Nat
  mask : Nat
  proof : Covered c mask

instance : Inhabited Row := ⟨⟨0,0,empty 0⟩⟩

open EricksonXorArithmetic in
def required (c m : Nat) : Bool :=
  forbidden.contains m && decide (m < c) &&
  (!bad.contains (m-1) || bad.contains (c-1)) &&
  (!bad.contains (m-2) || bad.contains (c-2))

end EricksonSevenFinite
