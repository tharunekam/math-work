module
public import ProfileMask
public section
namespace Erdos132.Coverage.ProjectionPeriodic
open Erdos132.Coverage Erdos132.Coverage.ProfileMask

/-- Repeat a finite truth table twice at each level. Each closed 4096-bit
column is assembled by at most ten shifts, with a universal bit theorem. -/
@[expose] def tile (width mask : Nat) : Nat → Nat
  | 0 => mask
  | d+1 =>
    let s := tile width mask d
    s ||| (s <<< (width*2^d))

theorem tile_bit (width mask : Nat) (f : Nat → Bool)
    (base : ∀ i, mask.testBit i = (decide (i<width) && f i))
    (period : ∀ i t, f (i+t*width) = f i)
    (d i : Nat) : (tile width mask d).testBit i = (decide (i<width*2^d) && f i) := by
  induction d generalizing i with
  | zero => simpa only [tile,Nat.pow_zero,Nat.mul_one] using base i
  | succ d ih =>
    rw [tile,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
    have twice : width*2^(d+1) = width*2^d+width*2^d := by
      rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    by_cases lo : i<width*2^d
    · have no : ¬i≥width*2^d := by omega
      have inside : i<width*2^(d+1) := by rw [twice]; omega
      simp [lo,no,inside]
    · have left : i≥width*2^d := Nat.le_of_not_lt lo
      have off : i-width*2^d+2^d*width=i := by rw [Nat.mul_comm (2^d) width]; omega
      have same : f (i-width*2^d)=f i := by
        exact (period (i-width*2^d) (2^d)).symm.trans (congrArg f off)
      have bound : i-width*2^d<width*2^d ↔ i<width*2^(d+1) := by rw [twice]; omega
      simp [lo,left,same,bound]

theorem digit_period (j t k : Nat) : digit (j+t*(4*(4^k))) k=digit j k := by
  apply Fin.ext
  change ((j+t*(4*(4^k)))/(4^k))%4=(j/(4^k))%4
  rw [←Nat.mul_assoc,Nat.add_mul_div_right _ _ (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0<4))),
      Nat.add_mul_mod_self_right]

theorem seed_interval (q c i : Nat) (hq : 0<q) (hc : c<4) :
    (c*q≤i ∧ i-c*q<q) ↔ (i<4*q ∧ i/q%4=c) := by
  have lo : c≤i/q ↔ c*q≤i := Nat.le_div_iff_mul_le hq
  have hi : i/q<c+1 ↔ i<(c+1)*q := Nat.div_lt_iff_lt_mul hq
  have domain : i/q<4 ↔ i<4*q := Nat.div_lt_iff_lt_mul hq
  have endpt : (c+1)*q=c*q+q := Nat.succ_mul c q
  constructor
  · rintro ⟨left,right⟩
    have l := lo.mpr left
    have upper : i<(c+1)*q := by rw [endpt]; omega
    have u := hi.mpr upper
    have equal : i/q=c := by omega
    exact ⟨domain.mp (by omega),by rw [equal,Nat.mod_eq_of_lt hc]⟩
  · rintro ⟨inside,rem⟩
    have inside' := domain.mpr inside
    rw [Nat.mod_eq_of_lt inside'] at rem
    have l := lo.mp (Nat.le_of_eq rem.symm)
    have u := hi.mp (by omega)
    rw [endpt] at u
    exact ⟨l,by omega⟩

theorem seed_bit (k : Fin 6) (c : Fin 4) (i : Nat) :
    (((2^(4^k.val)-1) <<< (c.val*(4^k.val))).testBit i) =
      (decide (i<4*(4^k.val)) && decide (digit i k.val=c)) := by
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.ext_iff]
  exact seed_interval (4^k.val) c.val i
    (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0<4))) c.isLt

/-- Exact seed table repeated across the domain gives a certified column. -/
theorem column_of_tile (k : Fin 6) (c : Fin 4) (width depth seed total : Nat)
    (w : width=4*(4^k.val)) (size : width*2^depth=total)
    (base : ∀ i, seed.testBit i = (decide (i<width) && decide (digit i k.val=c))) :
    tile width seed depth=column id total ⟨k,c⟩ := by
  apply Nat.eq_of_testBit_eq
  intro i
  have periodic (j t : Nat) : decide (digit (j+t*width) k.val=c)=decide (digit j k.val=c) := by
    rw [w,digit_period]
  rw [tile_bit width seed (fun j => decide (digit j k.val=c)) base periodic, column, bitmap_testBit, size]
  rfl

end Erdos132.Coverage.ProjectionPeriodic
#print axioms Erdos132.Coverage.ProjectionPeriodic.tile_bit
#print axioms Erdos132.Coverage.ProjectionPeriodic.column_of_tile
