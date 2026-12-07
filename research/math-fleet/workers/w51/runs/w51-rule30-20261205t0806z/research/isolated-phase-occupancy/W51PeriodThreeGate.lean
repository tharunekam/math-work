import W51MixedObservations
import W51ForcedRanks
import Mathlib.SetTheory.Cardinal.Finite

namespace W51.PeriodThreeGate
open W51.MixedObservations (Row Avoids)
open W51.ForcedPrefixes (pad prefix_local)
open W51.ForcedHalf (simulate simulate_evolves)
open W51.SevenHistory (pack packed_bound packed_value)

def digit (z t : Nat) := z.testBit (t%3)
abbrev Adj (z : Nat) := z=3 ∨ z=5 ∨ z=6 ∨ z=7
abbrev Single (z : Nat) := z=1 ∨ z=2 ∨ z=4

theorem covers (w : Nat → Bool) (period : ∀ t,w (t+3)=w t) (black : ∃t,w t=true) :
    ∃ z,0<z ∧ z<8 ∧ digit z=w := by
  let z := pack w 3 0
  have bound : z<8 := packed_bound _ _ _
  have back (a k : Nat) : w (a+3*k)=w a := by
    induction k with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,period,ih]
  have recovers : digit z=w := by
    funext t
    change (pack w 3 0).testBit (t%3)=w t
    rw [packed_value _ _ _ _ (Nat.mod_lt _ (by decide)),Nat.zero_add]
    simpa only [Nat.mod_add_div] using (back (t%3) (t/3)).symm
  have positive : 0<z := by
    by_contra fail
    have zero : z=0 := by omega
    obtain ⟨t,on⟩ := black
    have impossible := (congrFun recovers t).trans on
    change z.testBit (t%3)=true at impossible
    rw [zero,Nat.zero_testBit] at impossible <;> contradiction
  exact ⟨z,positive,bound,recovers⟩

private abbrev tiny (z x : Nat) := ∀ i : Fin 6, digit z i.val=true →
  simulate (digit z) x.testBit i.val 0≠digit z (i.val+1)

private theorem gate : ∀ z y : Fin 8, ∀ x : Fin 64,
    Adj z.val → 0<y.val → tiny z.val x.val → tiny y.val x.val →
    z.val=y.val ∨ z.val+y.val=7 := by decide +kernel

private theorem short_prefix (h : Nat) (six : 6≤h) (a : Row h) (z : Nat)
    (safe : Avoids (digit z) a) : tiny z (pack (pad a) 6 0) := by
  let x := pack (pad a) 6 0
  have init (j : Nat) (hj : j<6) :
      simulate (digit z) (pad a) 0 j=simulate (digit z) x.testBit 0 j := by
    change pad a j=x.testBit j
    simpa only [x,Nat.zero_add] using (packed_value (pad a) 6 0 j hj).symm
  intro i on
  have same := prefix_local (simulate_evolves (digit z) (pad a))
    (simulate_evolves (digit z) x.testBit) 6 init i.val 0 (by have hi:=i.isLt; omega)
  have legal := safe ⟨i.val,by have hi:=i.isLt; omega⟩ on
  change simulate (digit z) (pad a) i.val 0≠digit z (i.val+1) at legal
  change simulate (digit z) x.testBit i.val 0≠digit z (i.val+1)
  rwa [←same]

/-- A six-tick physical test rules out every incompatible pair for every
later horizon; only the complementary word can coexist. -/
theorem separation (h z y : Nat) (six : 6≤h) (adj : Adj z) (pos : 0<y) (small : y<8)
    (a : Row h) (left : Avoids (digit z) a) (right : Avoids (digit y) a) :
    z=y ∨ z+y=7 := by
  have hz : z<8 := by unfold Adj at adj; omega
  let x : Fin 64 := ⟨pack (pad a) 6 0,packed_bound _ _ _⟩
  exact gate ⟨z,hz⟩ ⟨y,small⟩ x adj pos (short_prefix h six a z left) (short_prefix h six a y right)

theorem complement_word (z y : Nat) (hz : z<8) (hy : y<8) (opposite : z+y=7) :
    digit y=fun t => !digit z t := by
  have table : ∀ a b : Fin 8, a.val+b.val=7 → ∀ i : Fin 3,
      b.val.testBit i.val=(!a.val.testBit i.val) := by decide +kernel
  funext t
  exact table ⟨z,hz⟩ ⟨y,hy⟩ opposite ⟨t%3,Nat.mod_lt _ (by decide)⟩

theorem unique_pair (h z y : Nat) (hz : z<8) (hy : y<8) (complement : z+y=7) :
    ∃! a : Row h,Avoids (digit z) a ∧ Avoids (digit y) a := by
  rw [complement_word z y hz hy complement]
  exact W51.MixedObservations.complementary h (digit z)

private noncomputable def codes (h z : Nat) : {a : Row h // Avoids (digit z) a} ≃
    Fin (2^(W51.ForcedRanks.whites (digit z) h)) where
  toFun a := W51.ForcedRanks.code (digit z) h a.val
  invFun n := ⟨W51.ForcedRanks.row (digit z) h n,W51.ForcedRanks.row_obeys (digit z) h n⟩
  left_inv a := Subtype.ext (W51.ForcedRanks.row_code (digit z) h a.val a.property)
  right_inv n := W51.ForcedRanks.code_row (digit z) h n

private theorem whites (m z : Nat) (hz : Adj z) : W51.ForcedRanks.whites (digit z) (m*3)=
    (if z=7 then 0 else m) := by
  induction m with
  | zero => rw [Nat.zero_mul,W51.ForcedRanks.whites]; split <;> rfl
  | succ m ih =>
    have r0 : (m*3)%3=0 := by omega
    have r1 : (m*3+1)%3=1 := by omega
    have r2 : (m*3+2)%3=2 := by omega
    rw [Nat.succ_mul]
    change W51.ForcedRanks.whites (digit z) (m*3+2+1)=_
    rw [W51.ForcedRanks.whites,W51.ForcedRanks.whites,W51.ForcedRanks.whites]
    rcases hz with h | h | h | h <;> subst z <;> simp [digit,r0,r1,r2,ih]

theorem row_count (m z : Nat) (hz : Adj z) :
    Nat.card {a : Row (m*3) // Avoids (digit z) a}=(if z=7 then 1 else 2^m) := by
  rw [Nat.card_congr (codes (m*3) z),Nat.card_eq_fintype_card,Fintype.card_fin,whites m z hz]
  by_cases last : z=7 <;> simp [last]

#print axioms separation
#print axioms unique_pair
#print axioms row_count
end W51.PeriodThreeGate
