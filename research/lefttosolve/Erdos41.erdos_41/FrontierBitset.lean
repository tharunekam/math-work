module

prelude
public import PrefixTransplant
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section

namespace Erdos41.FrontierBitset

/-- Shift the source bitset left by every element of the row and take the union. -/
def leftShiftUnion (s : Nat) : List Nat → Nat
  | [] => 0
  | a::row => (s <<< a) ||| leftShiftUnion s row

/-- Shift the source bitset right by every element of the row and take the union. -/
def rightShiftUnion (s : Nat) : List Nat → Nat
  | [] => 0
  | a::row => (s >>> a) ||| rightShiftUnion s row

def old3 (row : List Nat) : Nat :=
  leftShiftUnion (leftShiftUnion (leftShiftUnion 1 row) row) row

def blocked (row : List Nat) : Nat :=
  rightShiftUnion (rightShiftUnion (old3 row) row) row

private theorem or_witness {b c : Bool} (h : (b || c)=true) : b=true ∨ c=true := by
  cases b <;> cases c <;> simp_all

theorem left_witness (s : Nat) (row : List Nat) (i : Nat)
    (hb : (leftShiftUnion s row).testBit i=true) :
    ∃ a ∈ row, ∃ j, s.testBit j=true ∧ i=j+a := by
  induction row with
  | nil => simp [leftShiftUnion] at hb
  | cons a row ih =>
    rw [leftShiftUnion,Nat.testBit_or] at hb
    rcases or_witness hb with h | h
    · rw [Nat.testBit_shiftLeft] at h
      obtain ⟨hle, hbit⟩ := Bool.and_eq_true_iff.mp h
      have hh := of_decide_eq_true hle
      exact ⟨a, by simp, i-a, hbit, by omega⟩
    · obtain ⟨b, hbr, j, hj, he⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hbr,j,hj,he⟩

theorem right_witness (s : Nat) (row : List Nat) (i : Nat)
    (hb : (rightShiftUnion s row).testBit i=true) :
    ∃ a ∈ row, s.testBit (a+i)=true := by
  induction row with
  | nil => simp [rightShiftUnion] at hb
  | cons a row ih =>
    rw [rightShiftUnion,Nat.testBit_or] at hb
    rcases or_witness hb with h | h
    · exact ⟨a,by simp,by simpa only [Nat.testBit_shiftRight] using h⟩
    · obtain ⟨b,hbr,hbit⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hbr,hbit⟩

theorem old3_witness (row : List Nat) (i : Nat) (hb : (old3 row).testBit i=true) :
    ∃ c ∈ row, ∃ d ∈ row, ∃ e ∈ row, i=c+d+e := by
  obtain ⟨c,hc,j,hj,he₁⟩ := left_witness _ row i hb
  obtain ⟨d,hd,k,hk,he₂⟩ := left_witness _ row j hj
  obtain ⟨e,he,t,ht,he₃⟩ := left_witness 1 row k hk
  have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht
  exact ⟨c,hc,d,hd,e,he,by omega⟩

/-- A set bit gives the two old summands and three old summands responsible
for the blocked candidate. All five entries may be chosen with repetitions. -/
theorem blocked_witness (row : List Nat) (x : Nat) (hb : (blocked row).testBit x=true) :
    ∃ a ∈ row, ∃ b ∈ row, ∃ c ∈ row, ∃ d ∈ row, ∃ e ∈ row, x+a+b=c+d+e := by
  obtain ⟨a,ha,h₁⟩ := right_witness _ row x hb
  obtain ⟨b,hb',h₂⟩ := right_witness (old3 row) row (a+x) h₁
  obtain ⟨c,hc,d,hd,e,he,hs⟩ := old3_witness row (b+(a+x)) h₂
  exact ⟨a,ha,b,hb',c,hc,d,hd,e,he,by omega⟩

/-- No B₃ extension of the row contains a new candidate blocked by the bitset. -/
theorem blocked_excludes {P : Nat → Prop} (hP : PrefixTransplant.B3 P)
    (row : List Nat) (hrow : ∀ a ∈ row, P a) (x : Nat) (hx : x ∉ row)
    (hbit : (blocked row).testBit x=true) : ¬ P x := by
  intro hPx
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,hs⟩ := blocked_witness row x hbit
  have support (u v w : Nat) (hu : P u) (hv : P v) (hw : P w) :
      PrefixTransplant.Supported P [u,v,w] := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hp := hP [x,a,b] [c,d,e] (support _ _ _ hPx (hrow _ ha) (hrow _ hb))
    (support _ _ _ (hrow _ hc) (hrow _ hd) (hrow _ he)) rfl rfl (by
      simpa [Nat.add_assoc] using hs)
  have hm := hp.mem_iff.mp (show x ∈ [x,a,b] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl <;> exact hx (by assumption)

end Erdos41.FrontierBitset
#print axioms Erdos41.FrontierBitset.blocked_witness
#print axioms Erdos41.FrontierBitset.blocked_excludes
