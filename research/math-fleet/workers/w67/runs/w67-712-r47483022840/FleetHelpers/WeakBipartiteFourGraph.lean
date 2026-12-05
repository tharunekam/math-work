import Std

namespace FleetHelpers.WeakBipartiteFourGraph

def fourMask (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def fourOf (f : Fin 4→Bool) := fourMask (f 0) (f 1) (f 2) (f 3)

def fourSize (m : Fin 16) := (m.val.testBit 0).toNat+(m.val.testBit 1).toNat+(m.val.testBit 2).toNat+(m.val.testBit 3).toNat

theorem four_bits : ∀ a b c d : Bool, (fourMask a b c d).val.testBit 0=a ∧ (fourMask a b c d).val.testBit 1=b ∧ (fourMask a b c d).val.testBit 2=c ∧ (fourMask a b c d).val.testBit 3=d := by decide +kernel

theorem four_test (f : Fin 4→Bool) (i : Fin 4) : (fourOf f).val.testBit i.val=f i := by
  have h := four_bits (f 0) (f 1) (f 2) (f 3)
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases which with w|w|w|w
  · subst i; exact h.1
  · subst i; exact h.2.1
  · subst i; exact h.2.2.1
  · subst i; exact h.2.2.2

def sixMask (a b c d e f : Bool) : Fin 64 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat,by cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide⟩

def sixOf (f : Fin 6→Bool) := sixMask (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

def sixSize (m : Fin 64) := (m.val.testBit 0).toNat+(m.val.testBit 1).toNat+(m.val.testBit 2).toNat+(m.val.testBit 3).toNat+(m.val.testBit 4).toNat+(m.val.testBit 5).toNat

theorem six_bits : ∀ a b c d e f : Bool, (sixMask a b c d e f).val.testBit 0=a ∧ (sixMask a b c d e f).val.testBit 1=b ∧ (sixMask a b c d e f).val.testBit 2=c ∧ (sixMask a b c d e f).val.testBit 3=d ∧ (sixMask a b c d e f).val.testBit 4=e ∧ (sixMask a b c d e f).val.testBit 5=f := by decide +kernel

theorem six_test (f : Fin 6→Bool) (i : Fin 6) : (sixOf f).val.testBit i.val=f i := by
  have h := six_bits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases which with w|w|w|w|w|w
  · subst i; exact h.1
  · subst i; exact h.2.1
  · subst i; exact h.2.2.1
  · subst i; exact h.2.2.2.1
  · subst i; exact h.2.2.2.2.1
  · subst i; exact h.2.2.2.2.2

theorem four_size (f : Fin 4→Bool) : fourSize (fourOf f)=(f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat := by
  unfold fourSize
  rw [show (fourOf f).val.testBit 0=f 0 from four_test f 0,
    show (fourOf f).val.testBit 1=f 1 from four_test f 1,
    show (fourOf f).val.testBit 2=f 2 from four_test f 2,
    show (fourOf f).val.testBit 3=f 3 from four_test f 3]

theorem six_size (f : Fin 6→Bool) : sixSize (sixOf f)=(f 0).toNat+(f 1).toNat+(f 2).toNat+(f 3).toNat+(f 4).toNat+(f 5).toNat := by
  unfold sixSize
  rw [show (sixOf f).val.testBit 0=f 0 from six_test f 0,
    show (sixOf f).val.testBit 1=f 1 from six_test f 1,
    show (sixOf f).val.testBit 2=f 2 from six_test f 2,
    show (sixOf f).val.testBit 3=f 3 from six_test f 3,
    show (sixOf f).val.testBit 4=f 4 from six_test f 4,
    show (sixOf f).val.testBit 5=f 5 from six_test f 5]

/-- Pairs are in colexicographic order, with zero-based bit positions. -/
def ends (i : Fin 6) : Fin 4 × Fin 4 :=
  if i=0 then (0,1) else if i=1 then (0,2) else if i=2 then (1,2)
  else if i=3 then (0,3) else if i=4 then (1,3) else (2,3)

def meet (g h : Fin 64) := Fin.ofNat 64 (g.val &&& h.val)

def cut (g : Fin 64) : Nat :=
  ([0,1,1,1,1,1,1,2,1,1,1,1,2,2,2,2,1,1,2,2,1,1,2,2,1,2,2,2,2,2,2,2,1,2,1,2,1,2,1,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,2,1,2,2,2,2,2,2,3] : List Nat)[g.val]?.getD 4

def independent (g : Fin 64) (s : Fin 16) : Prop :=
  ∀ e : Fin 6,g.val.testBit e.val=true →
    ¬ (s.val.testBit (ends e).1.val=true ∧ s.val.testBit (ends e).2.val=true)

instance (g : Fin 64) (s : Fin 16) : Decidable (independent g s) := by unfold independent; infer_instance

set_option maxRecDepth 100000 in
theorem cover_bound : ∀ (g : Fin 64) (s : Fin 16), independent g s → fourSize s+cut g≤4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cover_attained : ∀ g : Fin 64, ∃ s : Fin 16, independent g s ∧ fourSize s+cut g=4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem meet_bits : ∀ (g h : Fin 64) (e : Fin 6),
    (meet g h).val.testBit e.val=(g.val.testBit e.val && h.val.testBit e.val) := by decide +kernel

def excess (g h : Fin 64) : Int :=
  14*(cut (meet g h):Int)-(sixSize g : Int)*(sixSize h : Int)

def coeff (g h : Fin 63) := excess g.succ h.succ

set_option maxRecDepth 100000 in
theorem coeff_symmetric : ∀ g h : Fin 63,coeff g h=coeff h g := by decide +kernel

theorem coeff_positive : ∀ g : Fin 63,0<coeff g g := by decide +kernel

theorem zero_row : ∀ g : Fin 64,excess 0 g=0 ∧ excess g 0=0 := by decide +kernel

end FleetHelpers.WeakBipartiteFourGraph
