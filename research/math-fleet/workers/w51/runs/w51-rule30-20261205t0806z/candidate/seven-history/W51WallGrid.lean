import W51WallControlledRows

/-! Group all western integers with the same quotient by 16 and an
explicit subset of their sixteen possible low digits. Under either
wall bit, at most two such groups result. The two new digit masks
depend on the old high part only through its two low bits. -/
namespace W51.WallGrid

open W51.ForcedPacked W51.WallControlledRows

private theorem interior (b : Bool) (x j : Nat) :
    (tick b x).testBit (j+1)=xor (x.testBit (j+2)) (x.testBit (j+1) || x.testBit j) :=
  (physical (fun _ => b) x).2 0 j

private theorem highBit (q r : Nat) (hr : r<16) (j : Nat) :
    (16*q+r).testBit (j+4)=q.testBit j := by
  have cut : (16*q+r) >>> 4=q := by
    rw [Nat.shiftRight_eq_div_pow]
    change (16*q+r)/16=q
    omega
  have eq := congrArg (fun v : Nat => v.testBit j) cut
  simpa only [Nat.testBit_shiftRight,Nat.add_comm 4 j] using eq

theorem common_high (b : Bool) (q r : Nat) (hr : r<16) :
    tick b (16*q+r)/32=tick false (16*q)/32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have sh (v : Nat) : (v/32).testBit j=v.testBit (5+j) := by
    simpa only [Nat.shiftRight_eq_div_pow] using (Nat.testBit_shiftRight (i:=5) (j:=j) v)
  rw [sh,sh,show 5+j=(j+4)+1 by omega,interior,interior]
  change xor ((16*q+r).testBit ((j+2)+4)) ((16*q+r).testBit ((j+1)+4) || (16*q+r).testBit (j+4)) =
    xor ((16*q+0).testBit ((j+2)+4)) ((16*q+0).testBit ((j+1)+4) || (16*q+0).testBit (j+4))
  rw [highBit q r hr,highBit q r hr,highBit q r hr,
    highBit q 0 (by decide),highBit q 0 (by decide),highBit q 0 (by decide)]

theorem local_low (b : Bool) (x : Nat) : tick b x%32=tick b (x%64)%32 := by
  apply Nat.eq_of_testBit_eq
  intro j
  change (tick b x%2^5).testBit j=(tick b (x%2^6)%2^5).testBit j
  simp only [Nat.testBit_mod_two_pow]
  by_cases inside : j<5
  · simp only [inside,decide_true,Bool.true_and]
    cases j with
    | zero =>
      change (tick b x).testBit 0=(tick b (x%2^6)).testBit 0
      rw [edge,edge]
      simp only [Nat.testBit_mod_two_pow] <;> rfl
    | succ j =>
      rw [interior,interior]
      simp only [Nat.testBit_mod_two_pow,show j<6 by omega,show j+1<6 by omega,
        show j+2<6 by omega,decide_true,Bool.true_and]
  · simp [inside]

def digits (m : Nat) := (List.range 16).filter m.testBit
def words (q m : Nat) := (digits m).map (fun r => 16*q+r)

def small (q r : Nat) (b : Bool) := tick b (16*q+r)%32
def accepts (q m c d : Nat) :=
  (List.range 16).any fun r => m.testBit r &&
    (decide (small q r false=16*c+d) || decide (small q r true=16*c+d))
def child (q m c : Nat) := W51.SevenHistory.pack (accepts q m c) 16 0

private theorem child_bit (q m c d r : Nat) (b : Bool) (hd : d<16) (hr : r<16)
    (bit : m.testBit r=true) (key : small q r b=16*c+d) :
    (child q m c).testBit d=true := by
  change (W51.SevenHistory.pack _ 16 0).testBit d=true
  rw [W51.SevenHistory.packed_value _ _ _ _ hd,Nat.zero_add]
  apply List.any_eq_true.mpr
  refine ⟨r,List.mem_range.mpr hr,?_⟩
  cases b <;> simp [bit,key]

def upper (q : Nat) := tick false (16*q)/32

theorem successors (q m x : Nat) (b : Bool) (mem : x∈words q m) :
    tick b x∈words (2*upper q) (child (q%4) m 0) ∨
    tick b x∈words (2*upper q+1) (child (q%4) m 1) := by
  obtain ⟨r,inside,rfl⟩ := List.mem_map.mp mem
  have pair := List.mem_filter.mp inside
  have hr : r<16 := List.mem_range.mp pair.1
  let y := tick b (16*q+r)
  have hy : y/32=upper q := common_high b q r hr
  have small_eq : small (q%4) r b=y%32 := by
    change tick b (16*(q%4)+r)%32=tick b (16*q+r)%32
    rw [local_low b (16*q+r),show (16*q+r)%64=16*(q%4)+r by omega]
  have make (c : Nat) (hc : y%32=16*c+y%16) :
      y∈words (2*upper q+c) (child (q%4) m c) := by
    apply List.mem_map.mpr
    refine ⟨y%16,List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩,?_⟩
    · exact child_bit (q%4) m c (y%16) r b (Nat.mod_lt _ (by decide)) hr pair.2 (small_eq.trans hc)
    · omega
  by_cases low : y%32<16
  · exact Or.inl (make 0 (by omega))
  · exact Or.inr (make 1 (by omega))

def cover : Nat → Nat → Nat → List Nat
  | 0,q,m => words q m
  | n+1,q,m => if m=0 then [] else
      cover n (2*upper q) (child (q%4) m 0) ++ cover n (2*upper q+1) (child (q%4) m 1)

theorem complete (w : Nat → Bool) (n q m x : Nat) (mem : x∈words q m) :
    rows w x n∈cover n q m := by
  induction n generalizing w x q m with
  | zero => exact mem
  | succ n ih =>
    have ne : m≠0 := by
      rintro rfl
      obtain ⟨r,inside,_⟩ := List.mem_map.mp mem
      have bad := (List.mem_filter.mp inside).2
      simp at bad
    rw [shift,cover,if_neg ne,List.mem_append]
    rcases successors q m x (w 0) mem with left | right
    · exact Or.inl (ih _ _ _ _ left)
    · exact Or.inr (ih _ _ _ _ right)

/-- Any positive local weight bound extends to all temporal drivers
by induction, even if two groups happen to share descendants. -/
theorem weighted (weight : Nat → Nat) (Valid : Nat → Prop)
    (initial : ∀ m, Valid m → (digits m).length≤weight m)
    (step : ∀ m, Valid m → ∀ h, h<4 →
      Valid (child h m 0) ∧ Valid (child h m 1) ∧
        16*(weight (child h m 0)+weight (child h m 1))≤21*weight m)
    (n q m : Nat) (valid : Valid m) :
    (cover n q m).length*16^n≤weight m*21^n := by
  induction n generalizing q m with
  | zero => simpa [cover,words] using initial m valid
  | succ n ih =>
    by_cases empty : m=0
    · simp [cover,empty]
    obtain ⟨left,right,mass⟩ := step m valid (q%4) (Nat.mod_lt _ (by decide))
    let a := child (q%4) m 0
    let b := child (q%4) m 1
    have l := ih (2*upper q) a left
    have r := ih (2*upper q+1) b right
    let A := (cover n (2*upper q) a).length
    let B := (cover n (2*upper q+1) b).length
    have joined : A*16^n+B*16^n≤(weight a+weight b)*21^n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add l r
    have scaled := Nat.mul_le_mul_left 16 joined
    have room := Nat.mul_le_mul_right (21^n) mass
    rw [cover,if_neg empty,List.length_append,Nat.pow_succ,Nat.pow_succ]
    change (A+B)*(16^n*16)≤weight m*(21^n*21)
    calc
      _ = 16*(A*16^n+B*16^n) := by rw [← Nat.add_mul]; ac_rfl
      _ ≤ 16*((weight a+weight b)*21^n) := scaled
      _ = (16*(weight a+weight b))*21^n := by ac_rfl
      _ ≤ (21*weight m)*21^n := room
      _ = _ := by ac_rfl

#print axioms common_high
#print axioms local_low
#print axioms successors
#print axioms complete
#print axioms weighted
end W51.WallGrid
