prelude
import BinaryFibers

namespace Erdos77Binary

/-- The actual symmetric, loopless coloring on the nonzero vectors. -/
def Edge (n : Nat) (s : Bool) (u v : Cube n) : Prop :=
  u ≠ origin n ∧ v ≠ origin n ∧ u ≠ v ∧ dot n u v = s

theorem edge_symm {n : Nat} {s : Bool} {u v : Cube n} (h : Edge n s u v) : Edge n s v u :=
  ⟨h.2.1,h.1,Ne.symm h.2.2.1,(dot_comm n v u).trans h.2.2.2⟩

theorem edge_irrefl (n : Nat) (s : Bool) (u : Cube n) : ¬ Edge n s u u :=
  fun h => h.2.2.1 rfl

theorem edge_partition {n : Nat} {u v : Cube n} (hu : u ≠ origin n) (hv : v ≠ origin n)
    (hne : u ≠ v) : Edge n false u v ↔ ¬ Edge n true u v := by
  cases h : dot n u v <;> simp [Edge, hu, hv, hne, h]

/-- Cardinality by binary coordinate enumeration. -/
private noncomputable def count1 (P : Prop) : Int := @ite Int P (Classical.propDecidable P) 1 0

noncomputable def mass (n : Nat) (P : Cube n → Prop) : Int :=
  total n (fun x => count1 (P x))

private theorem total_zero (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Int.add_zero]

private theorem add_total (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x+g x) = total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem mass_step (n : Nat) (P : Cube (n+1) → Prop) :
    mass (n+1) P = mass n (fun x => P (false,x)) + mass n (fun x => P (true,x)) := rfl

private theorem origin_mass (n : Nat) : mass n (fun x => x = origin n) = 1 := by
  induction n with
  | zero =>
    exact if_pos (show (() : Cube 0)=origin 0 from rfl)
  | succ n ih =>
    rw [mass_step]
    have l : (fun x : Cube n => (false,x) = origin (n+1)) = (fun x => x=origin n) := by
      funext x
      apply propext
      exact ⟨fun h => congrArg Prod.snd h, fun h => congrArg (fun z => (false,z)) h⟩
    have r : (fun x : Cube n => (true,x) = origin (n+1)) = (fun _ => False) := by
      funext x
      apply propext
      exact ⟨fun h => Bool.noConfusion (congrArg Prod.fst h), False.elim⟩
    have none : mass n (fun _ => False) = 0 := by simp only [mass, count1, if_false, total_zero]
    erw [l,r,ih,none]
    rfl

theorem vertices (n : Nat) : mass n (fun x => x ≠ origin n) = (2:Int)^n - 1 := by
  have diff (x : Cube n) : count1 (x ≠ origin n) + count1 (x = origin n) = 1 := by
    by_cases h : x=origin n <;> simp [h, count1]
  have q := congrArg (total n) (funext diff)
  rw [add_total, total_one] at q
  change mass n (fun x => x ≠ origin n) + mass n (fun x => x = origin n) = (2:Int)^n at q
  rw [origin_mass] at q
  omega

/-- Every actual red or blue degree is at most 2^n/2. -/
theorem graph_degree (n : Nat) (u : Cube n) (hu : u ≠ origin n) (s : Bool) :
    2*mass n (Edge n s u) ≤ (2:Int)^n := by
  classical
  have le : mass n (Edge n s u) ≤ total n (fun x => ind s (dot n u x)) := by
    apply total_mono
    intro x
    by_cases hx : Edge n s u x
    · simp [count1, hx, ind, hx.2.2.2]
    · simp only [count1, hx, if_false, ind]
      split <;> decide
  have exactSize := single_fiber n u hu s
  omega

/-- All four common-neighbour color combinations have size at most 2^n/4. -/
theorem graph_codegree (n : Nat) (u v : Cube n) (hu : u ≠ origin n) (hv : v ≠ origin n)
    (hne : u ≠ v) (s t : Bool) :
    4*mass n (fun x => Edge n s u x ∧ Edge n t v x) ≤ (2:Int)^n := by
  classical
  have le : mass n (fun x => Edge n s u x ∧ Edge n t v x) ≤
      total n (fun x => both s t (dot n u x) (dot n v x)) := by
    apply total_mono
    intro x
    by_cases hx : Edge n s u x ∧ Edge n t v x
    · simp [count1, hx, both, hx.1.2.2.2, hx.2.2.2.2]
    · simp only [count1, hx, if_false, both]
      split <;> decide
  have exactSize := pair_fiber n u v hu hv hne s t
  omega

end Erdos77Binary

#print axioms Erdos77Binary.edge_symm
#print axioms Erdos77Binary.edge_irrefl
#print axioms Erdos77Binary.edge_partition
#print axioms Erdos77Binary.vertices
#print axioms Erdos77Binary.graph_degree
#print axioms Erdos77Binary.graph_codegree
