import Compact33

/-! Physical meaning of the regional counters and fixed hole units in p00. -/
namespace Packing33Pilot.P00
open Std.Sat

def baseOffset (q : Fin 4) : Nat :=
  if q.val = 0 then 0 else if q.val = 1 then 512 else if q.val = 2 then 1792 else 3072

def regionalHole (q : Fin 4) (i : Nat) : Nat := 3845 + pointCode (regionPoint q i)
def regionalRow (q : Fin 4) (i : Nat) : Nat := 4934 + baseOffset q + i * cap q

theorem cap_pos (q : Fin 4) : 0 < cap q := by
  unfold cap
  split <;> omega

theorem slot_decode (s : Slot) : slotOfCode (slotCode s) = s := by
  rcases s with ⟨r,c,a,b⟩
  simp only [slotOfCode,slotCode,Prod.mk.injEq,Fin.ext_iff]
  omega

theorem dimacs_place (x : Slot → Bool) (s : Slot) :
    dimacsValue x (varCode (.place s)) = x s := by
  have bound := slotCode_lt s
  have nz : slotCode s + 1 ≠ 0 := by omega
  have ub : slotCode s + 1 ≤ 3844 := by omega
  simp [varCode,dimacsValue,nz,ub,slot_decode]

theorem dimacs_hole (x : Slot → Bool) (p : CellId) :
    dimacsValue x (varCode (.hole p)) = decide (pointOf p ∈ selectedHoles x) := by
  have nz : 3845 + p.val ≠ 0 := by omega
  have low : ¬ 3845 + p.val ≤ 3844 := by omega
  have high : 3845 + p.val ≤ 4933 := by omega
  have decode : cellOfCode p.val = p := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt p.isLt
  simp [varCode,dimacsValue,nz,low,high,decode]

theorem regional_point_inside (q : Fin 4) (i : Nat) (hi : i < 256) :
    regionPoint q i ∈ board 33 := by
  rw [mem_board]
  unfold regionPoint
  split_ifs <;> dsimp <;> omega

theorem point_decode {p : Cell} (hp : p ∈ board 33) :
    pointOf (cellOfCode (pointCode p)) = p := by
  rcases p with ⟨r,c⟩
  have inside := mem_board.mp hp
  simp only [pointOf,cellOfCode,pointCode,Prod.mk.injEq]
  dsimp at inside ⊢
  omega

theorem regional_hole_value (x : Slot → Bool) (q : Fin 4) (i : Nat) (hi : i < 256) :
    dimacsValue x (regionalHole q i) = decide (regionPoint q i ∈ selectedHoles x) := by
  have inside := regional_point_inside q i hi
  have hcode : pointCode (regionPoint q i) < 1089 := by
    have h := mem_board.mp inside
    unfold pointCode
    omega
  let p : CellId := ⟨pointCode (regionPoint q i),hcode⟩
  have decoder : cellOfCode (pointCode (regionPoint q i)) = p := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hcode
  have hp : pointOf p = regionPoint q i := by
    rw [←decoder]
    exact point_decode inside
  simpa only [varCode,regionalHole,hp] using dimacs_hole x p

theorem regional_counter_value (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : i < 256) (hj : j < cap q) :
    dimacsValue x (regionalRow q i + j) =
      decide (j < prefixCount (regionHoles x q) (i+1)) := by
  fin_cases q <;>
    dsimp [regionalRow,baseOffset,cap] at hj ⊢ <;>
    simp only [dimacsValue] <;>
    split_ifs <;> try omega
  all_goals
    dsimp [localCounter,cap]
    congr 3 <;> omega

theorem previous_row (q : Fin 4) (i j : Nat) (hi : 0 < i) :
    regionalRow q i - cap q + j = regionalRow q (i-1) + j := by
  fin_cases q <;> dsimp [regionalRow,baseOffset,cap] <;> omega

theorem previous_last (q : Fin 4) (i : Nat) (hi : 0 < i) :
    regionalRow q i - 1 = regionalRow q (i-1) + (cap q-1) := by
  fin_cases q <;> dsimp [regionalRow,baseOffset,cap] <;> omega

theorem regional_seed (x : Slot → Bool) (q : Fin 4) (i : Nat) (hi : i < 256) :
    ([(regionalHole q i,false),(regionalRow q i,true)] : Rup.Clause).eval
      (dimacsValue x) = true := by
  have row := regional_counter_value x q i 0 hi (cap_pos q)
  have hole := regional_hole_value x q i hi
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi,h]
    have next := counter_seed (regionHoles x q) i member
    simpa [CNF.Clause.eval,hole,Nat.add_zero,h] using row.trans (by simp [next])
  · simp [CNF.Clause.eval,hole,h]

theorem regional_carry (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : 0 < i) (hi' : i < 256) (hj : j < cap q) :
    ([(regionalRow q i-cap q+j,false),(regionalRow q i+j,true)] : Rup.Clause).eval
      (dimacsValue x) = true := by
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) j hp hj
  have next := regional_counter_value x q i j hi' hj
  rw [ip] at prev
  rw [previous_row q i j hi]
  by_cases h : j < prefixCount (regionHoles x q) i
  · have step := counter_carry (regionHoles x q) i j h
    simp [CNF.Clause.eval,prev,next,h,step]
  · simp [CNF.Clause.eval,prev,h]

theorem regional_step (x : Slot → Bool) (q : Fin 4) (i j : Nat)
    (hi : 0 < i) (hi' : i < 256) (hj : j+1 < cap q) :
    ([(regionalHole q i,false),(regionalRow q i-cap q+j,false),
        (regionalRow q i+j+1,true)] : Rup.Clause).eval (dimacsValue x) = true := by
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) j hp (by omega)
  have next := regional_counter_value x q i (j+1) hi' hj
  have hole := regional_hole_value x q i hi'
  rw [ip] at prev
  rw [previous_row q i j hi]
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi',h]
    by_cases old : j < prefixCount (regionHoles x q) i
    · have step := counter_step (regionHoles x q) i j member old
      simp [CNF.Clause.eval,Nat.add_assoc,prev,next,hole,h,old,step]
    · simp [CNF.Clause.eval,prev,hole,h,old]
  · simp [CNF.Clause.eval,hole,h]

theorem regional_overflow (x : Slot → Bool) (sig : Signature x) (q : Fin 4) (i : Nat)
    (hi : 0 < i) (hi' : i < 256) :
    ([(regionalHole q i,false),(regionalRow q i-1,false)] : Rup.Clause).eval
      (dimacsValue x) = true := by
  have capPositive := cap_pos q
  have hp : i-1 < 256 := by omega
  have ip : i-1+1 = i := by omega
  have prev := regional_counter_value x q (i-1) (cap q-1) hp (by omega)
  have hole := regional_hole_value x q i hi'
  rw [ip] at prev
  rw [previous_last q i hi]
  by_cases h : regionPoint q i ∈ selectedHoles x
  · have member : i ∈ regionHoles x q := by simp [regionHoles,hi',h]
    have bound := le_trans (prefix_le_total (regionHoles x q) (i+1)) (sig.1 q)
    have growth := prefix_succ (regionHoles x q) i
    rw [if_pos member] at growth
    have no : ¬ cap q-1 < prefixCount (regionHoles x q) i := by omega
    simp [CNF.Clause.eval,hole,prev,h,no]
  · simp [CNF.Clause.eval,hole,h]

theorem cross_unit (x : Slot → Bool) (sig : Signature x) (p : CellId)
    (axis : (pointOf p).1=16 ∨ (pointOf p).2=16) :
    ([(3845+p.val,false)] : Rup.Clause).eval (dimacsValue x) = true := by
  have no : pointOf p ∉ selectedHoles x := by
    intro h
    have hh := sig.2.1 (pointOf p) h
    rcases axis with r | c
    · exact hh.1 r
    · exact hh.2 c
  have value : dimacsValue x (3845+p.val) = false := by
    simpa [varCode,no] using dimacs_hole x p
  simp [CNF.Clause.eval,value]

theorem fixed_unit (x : Slot → Bool) (sig : Signature x) (p : CellId)
    (corner : ((pointOf p).1 < 16 ∧ (pointOf p).2 < 16) ∨
      (16 < (pointOf p).1 ∧ 16 < (pointOf p).2)) :
    ([(3845+p.val, decide (pointOf p=(2,3) ∨ pointOf p=(3,0) ∨
      pointOf p=(30,29) ∨ pointOf p=(29,32)))] : Rup.Clause).eval (dimacsValue x) = true := by
  have iffHole := sig.2.2 (pointOf p) corner
  have value := dimacs_hole x p
  simp only [varCode,iffHole] at value
  simp [CNF.Clause.eval,value]

end Packing33Pilot.P00
