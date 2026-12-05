module
public import FibonacciLayers
public import PhaseWindow
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace A154258.Gaps

structure Forbidden where
  p : Nat
  prime : Nat.Prime p
  residue : Nat

def Forbidden.avoids (c : Forbidden) (s t : Nat) : Prop :=
  (Nat.fib s : ZMod c.p)+(Nat.fib t : ZMod c.p)^2 ≠ (c.residue : ZMod c.p)

theorem Forbidden.row (c : Forbidden) (r t : Nat) :
    ∃ l : Layer, ∀ i, l.safe i ↔ c.avoids (r+6*i) t := by
  let : Fact c.p.Prime := ⟨c.prime⟩
  obtain ⟨l,hl⟩ := ordinary_phase_layer r ((c.residue : ZMod c.p)-(Nat.fib t : ZMod c.p)^2)
  refine ⟨l,?_⟩
  intro i
  exact (hl i).trans (not_congr eq_sub_iff_add_eq)

theorem Forbidden.column (c : Forbidden) (s r : Nat) :
    ∃ l : Layer, ∀ j, l.safe j ↔ c.avoids s (r+6*j) := by
  let : Fact c.p.Prime := ⟨c.prime⟩
  obtain ⟨l,hl⟩ := square_phase_layer r ((c.residue : ZMod c.p)-(Nat.fib s : ZMod c.p))
  refine ⟨l,?_⟩
  intro j
  have hh := (hl j).trans (not_congr eq_sub_iff_add_eq)
  simpa only [Forbidden.avoids,add_comm ((Nat.fib s : ZMod c.p))] using hh

theorem gap_of_layers {α : Type*} (ps : List α) (ok : α → Nat → Prop)
    (one : ∀ p, ∃ l : Layer, ∀ i, l.safe i ↔ ok p i)
    (hit : ∃ i, ∀ p ∈ ps, ok p i) (a : Nat) :
    ∃ i < 3^ps.length, ∀ p ∈ ps, ok p (a+i) := by
  classical
  let f (p : α) := (one p).choose
  let ls := ps.map f
  have spec (i : Nat) : (∀ l ∈ ls, l.safe i) ↔ ∀ p ∈ ps, ok p i := by
    constructor
    · intro h p hp
      exact ((one p).choose_spec i).mp (h _ (List.mem_map_of_mem hp))
    · intro h l hl
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
      exact ((one p).choose_spec i).mpr (h p hp)
  obtain ⟨i,hi⟩ := hit
  obtain ⟨u,hu,g⟩ := two_class_gap ls ⟨i,(spec i).mpr hi⟩ a
  exact ⟨u,by simpa only [ls,List.length_map] using hu,(spec _).mp g⟩

/-- Every independently translated pair of index intervals contains an escape
from any finite prime assignment admitting one escape, in the same two
index phases modulo six as the seed. -/
theorem fibonacci_rectangle (ps : List Forbidden) (s₀ t₀ : Nat)
    (seed : ∀ p ∈ ps, p.avoids s₀ t₀) (a b : Nat) :
    ∃ s, a ≤ s ∧ s < a+6*3^ps.length ∧ ∃ t, b ≤ t ∧ t < b+6*3^ps.length ∧
      s%6=s₀%6 ∧ t%6=t₀%6 ∧ ∀ p ∈ ps, p.avoids s t := by
  let r := s₀%6
  let v := t₀%6
  let P := fun i j => ∀ p ∈ ps, p.avoids (r+6*i) (v+6*j)
  have first : P (s₀/6) (t₀/6) := by
    simpa only [P,r,v,Nat.mod_add_div] using seed
  have rows (i j : Nat) (hi : P i j) (A : Nat) : ∃ u < 3^ps.length, P (A+u) j :=
    gap_of_layers ps (fun p k => p.avoids (r+6*k) (v+6*j))
      (fun p => p.row r (v+6*j)) ⟨i,hi⟩ A
  have cols (i j : Nat) (hi : P i j) (B : Nat) : ∃ u < 3^ps.length, P i (B+u) :=
    gap_of_layers ps (fun p k => p.avoids (r+6*i) (v+6*k))
      (fun p => p.column (r+6*i) v) ⟨j,hi⟩ B
  obtain ⟨q,hq⟩ := full_phase_run (m := 6) (by decide) (Nat.mod_lt s₀ (by decide)) a (3^ps.length)
  obtain ⟨w,hw⟩ := full_phase_run (m := 6) (by decide) (Nat.mod_lt t₀ (by decide)) b (3^ps.length)
  obtain ⟨i,hi,j,hj,h⟩ := escape_in_rectangle P _ _ rows cols ⟨_,_,first⟩ q w
  refine ⟨r+6*(q+i),(hq i hi).1,(hq i hi).2,v+6*(w+j),(hw j hj).1,(hw j hj).2,?_,?_,h⟩
  · dsimp [r]
    omega
  · dsimp [v]
    omega

end A154258.Gaps
#print axioms A154258.Gaps.fibonacci_rectangle
