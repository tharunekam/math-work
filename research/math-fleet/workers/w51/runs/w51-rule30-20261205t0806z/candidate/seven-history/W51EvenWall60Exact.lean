import W51EvenWall60Bounds
import W51ForcedPacked

/-! Two matching code values identify the whole finite initial row.
The four extremal words are checked independently by ordinary scalar
forward evolution after reconstruction of the inverse certificate. -/
namespace W51.EvenWall60Exact

open W51.EvenWallCheck W51.EvenWall60Calibration W51.EvenWall60Bounds
open W51.EvenWall60Blocks W51.EvenWallCover W51.ForcedHalf

def binary (x t j : Nat) := (scalar x t).testBit j

private theorem rows_eq (x t : Nat) :
    W51.ForcedPacked.rows (fun _ => false) x t=scalar x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change W51.ForcedPacked.tick false (W51.ForcedPacked.rows (fun _ => false) x t)=wallStep (scalar x t)
    rw [ih] <;> rfl

theorem evolves (x : Nat) : Evolves (fun _ => false) (binary x) := by
  have eq : W51.ForcedPacked.cells (fun _ => false) x=binary x := by
    funext t j
    change (W51.ForcedPacked.rows (fun _ => false) x t).testBit j=(scalar x t).testBit j
    rw [rows_eq]
  rw [← eq]
  exact W51.ForcedPacked.physical _ x

private theorem seed_finite (a : Fin 4) (j : Nat) (hj : 60≤j) :
    binary (seed a.val) 0 j=false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (witnesses a).1 (Nat.pow_le_pow_right Nat.zero_lt_two hj))

private theorem seed_black (a : Fin 4) (t : Nat) (ht : t<113) (even : t%2=0) :
    binary (seed a.val) t 0=true := by
  have y := (witnesses a).2.1 ⟨t/2,by omega⟩
  change (scalar (seed a.val) (2*(t/2))).testBit 0=true at y
  rw [show 2*(t/2)=t by omega] at y
  exact y

set_option maxRecDepth 100000 in
private theorem exact_codes : ∀ a : Fin 4, chunk 60 18 (binary (seed a.val))=1400 ∧
    lane 18 (binary (seed a.val))=1992+a.val := by decide +kernel

private theorem same_trajectory {X Y} (ex : Evolves (fun _ => false) X)
    (ey : Evolves (fun _ => false) Y) (init : ∀ j, X 0 j=Y 0 j) (t j : Nat) : X t j=Y t j := by
  induction t generalizing j with
  | zero => exact init j
  | succ t ih =>
    cases j with
    | zero => rw [ex.1,ey.1,ih 1,ih 0]
    | succ j => rw [ex.2,ey.2,ih (j+2),ih (j+1),ih j]

/-- The four listed initial rows exhaust all physical width-60 starts
black at every even time through 112. The fourth is the published
width-60 witness in the sponsor's Rule30ZeroBoundaryDeathTimes. -/
theorem extremals (all : Chunks 0 4096) {X} (ex : Evolves (fun _ => false) X)
    (finite : ∀ j, 60≤j → X 0 j=false) :
    (∀ t, t<113 → t%2=0 → X t 0=true) ↔ ∃ a : Fin 4, ∀ j, X 0 j=(seed a.val).testBit j := by
  constructor
  · intro black
    obtain ⟨hc,le,lt⟩ := surviving_code all ex finite black
    let a : Fin 4 := ⟨lane 18 X-1992,by omega⟩
    let Y := binary (seed a.val)
    have same_c : chunk 60 18 X=chunk 60 18 Y := hc.trans (exact_codes a).1.symm
    have eq : 1992+a.val=lane 18 X := by dsimp [a]; omega
    have same_l : lane 18 X=lane 18 Y := eq.symm.trans (exact_codes a).2.symm
    refine ⟨a,?_⟩
    intro j
    have x := row_covers ex 60 113 18 finite (fun t ht => black t (by omega)) j
    have y := row_covers (evolves (seed a.val)) 60 113 18 (seed_finite a)
      (fun t ht => seed_black a t (by omega)) j
    rw [same_c,same_l] at x
    exact x.symm.trans y
  · rintro ⟨a,eq⟩ t ht he
    rw [same_trajectory ex (evolves (seed a.val)) eq t 0]
    exact seed_black a t ht he

theorem sharp (all : Chunks 0 4096) :
    (∀ x : Nat, x<2^60 → ∃ t, t≤114 ∧ t%2=0 ∧ binary x t 0=false) ∧
    (∃ x : Nat, x<2^60 ∧ (∀ t, t<114 → t%2=0 → binary x t 0=true) ∧ binary x 114 0=false) := by
  constructor
  · intro x hx
    apply deadline all (evolves x)
    intro j le
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right Nat.zero_lt_two le))
  · let a : Fin 4 := 3
    refine ⟨seed a.val,(witnesses a).1,?_,(witnesses a).2.2.1⟩
    intro t ht even
    exact seed_black a t (by omega) even

#print axioms evolves
#print axioms extremals
#print axioms sharp
end W51.EvenWall60Exact
