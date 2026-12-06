import Lean
open Lean Grind

namespace MO515077.ExposedTerminal

def rows : List (List Nat) := [
  [0,4,6,8,10],
  [8,10,12,14,15],
  [12,14,16,17,18],
  [16,18,19,20,22],
  [20,21,22,24,26],
  [22,23,25,27,28],
  [24,26,28,29,30],
  [30,31,32,33,35],
  [32,33,34,36,38],
  [36,37,38,40,41],
  [40,41,42,43,44],
  [44,45,46,47,48],
  [48,49,50,51,52],
  [50,51,52,53,54],
  [54,55,56,57,58],
  [58,59,60,61,62],
  [60,61,62,63,64],
  [64,65,66,67,68],
  [68,69,70,71,72],
  [72,73,74,75,76],
  [76,77,78,79,80],
  [78,79,80,81,82]
]

def val (p s : Nat) : Nat := (rows.getD p []).getD s 0

def check : Bool :=
  (List.range 17).all fun p =>
    (decide (2*p≤24 → 4*p≤val p 0)) &&
    ((List.range 5).all fun s => (List.range 17).all fun j =>
      decide ((s=2 ∨ s=4) ∧ 2*j≤p ∧ 2*p+s≤32 →
        2*(2*p+s)≤2*val j (s/2)+val (p-2*j) 0))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem table_checked : check = true := by decide

theorem paired_final (p previous : Nat) (small : 2*p≤24)
    (transport : val p 0 ≤ previous+2*p) : 2*p ≤ previous := by
  have h := table_checked
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : p < 17 := by omega
  have hcap := (h p hp).1 small
  omega

theorem mixed_final (p s j previous : Nat)
    (single : s=2 ∨ s=4) (size : 2*p+s≤32) (mirror : 2*j≤p)
    (transport : 2*val j (s/2)+val (p-2*j) 0 ≤ previous+(2*p+s)) :
    2*p+s ≤ previous := by
  have h := table_checked
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  have hp : p<17 := by omega
  have hs : s<5 := by omega
  have hj : j<17 := by omega
  have hcap := (h p hp).2 s hs j hj ⟨single,mirror,size⟩
  omega

/-- Integral determinant calculation separating the two terminal pure components. -/
theorem pure_trace (n t i j k l : Int)
    (h : (1+n*i)*(1+n*l)-(t+n*j)*(n*k)=1) :
    n^2 ∣ (1+n*i)+(1+n*l)-(n*k)*t-2 := by
  refine ⟨j*k-i*l, ?_⟩
  calc
    _ = n^2*(j*k-i*l)+(((1+n*i)*(1+n*l)-(t+n*j)*(n*k))-1) := by grind
    _ = _ := by rw [h] <;> grind

/-- Reflected mixed components exhaust the support in exactly the deficient cases. -/
def extendedCheck : Bool :=
  (List.range 22).all fun p => (List.range 5).all fun s => (List.range 22).all fun j =>
    decide ((s=2 ∨ s=4) ∧ 2*j≤p ∧ 2*p+s≤42 →
      2*(2*p+s)≤2*val j (s/2)+val (p-2*j) 0+(if 2*j=p then 2*s else 0))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem extended_table : extendedCheck = true := by decide

theorem mixed_final_42 (p s j previous : Nat)
    (single : s=2 ∨ s=4) (size : 2*p+s≤42) (mirror : 2*j≤p)
    (transport : 2*val j (s/2)+val (p-2*j) 0+(if 2*j=p then 2*s else 0)
       ≤ previous+(2*p+s)) : 2*p+s ≤ previous := by
  have h := extended_table
  simp only [extendedCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have hp : p<22 := by omega
  have hs : s<5 := by omega
  have hj : j<22 := by omega
  have bound := h p hp s hs j hj ⟨single,mirror,size⟩
  omega

/-- Bottom rows of equal signed half-words force a literal integral upper translation. -/
theorem upper_half_row (c d e f g h : Int) (det : e*h-f*g=1)
    (hc : c= -g) (hd : d=e) : c*e+d*g=0 ∧ c*f+d*h=1 := by
  subst c
  subst d
  exact ⟨by grind, by grind⟩

end MO515077.ExposedTerminal

#print axioms MO515077.ExposedTerminal.paired_final
#print axioms MO515077.ExposedTerminal.mixed_final
#print axioms MO515077.ExposedTerminal.pure_trace

#print axioms MO515077.ExposedTerminal.mixed_final_42
#print axioms MO515077.ExposedTerminal.upper_half_row
