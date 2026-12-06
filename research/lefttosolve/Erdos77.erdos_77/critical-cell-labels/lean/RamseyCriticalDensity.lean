prelude
import RamseyCriticalRows
import RamseyCubeFamily

namespace Erdos77ExtensionRows

open Erdos77Binary (Cube total)
open Erdos77CubeWalk (distance family_bound)
open Erdos77CycleGap (bit)

/-- The finite neighborhood represented by a Boolean cube word. -/
def wordRow : (n : Nat) → Cube n → Mask
  | 0,_,_ => false
  | n+1,(b,x),i => if i=n then b else wordRow n x i

def ofRow : (n : Nat) → Mask → Cube n
  | 0,_ => ()
  | n+1,r => (r n,ofRow n r)

/-- Every finite neighborhood has a word with exactly its entries. -/
theorem entries_ofRow (n : Nat) (r : Mask) (i : Nat) (hi : i<n) :
    wordRow n (ofRow n r) i=r i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i=n
    · simp [ofRow,wordRow,eq]
    · simpa [ofRow,wordRow,eq] using ih (by omega)

/-- Finite neighborhoods represented by different words never coincide. -/
theorem ofRow_entries (n : Nat) (x : Cube n) : ofRow n (wordRow n x)=x := by
  have congr (k : Nat) (r s : Mask) (eq : ∀i,i<k → r i=s i) : ofRow k r=ofRow k s := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (r k,ofRow k r)=(s k,ofRow k s)
      rw [eq k (by omega),ih (fun i hi => eq i (by omega))]
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩
    change (wordRow (n+1) (b,x) n,ofRow n (wordRow (n+1) (b,x)))=(b,x)
    have h:=congr n (wordRow (n+1) (b,x)) (wordRow n x) (fun i hi => by simp [wordRow,Nat.ne_of_lt hi])
    rw [h,ih]
    simp [wordRow] <;> rfl

theorem word_distance (n : Nat) (x y : Cube n) :
    size n (fun i => wordRow n x i ^^ wordRow n y i)=distance n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    have old : size n (fun i => wordRow (n+1) (b,x) i ^^ wordRow (n+1) (c,y) i)=
      size n (fun i => wordRow n x i ^^ wordRow n y i) :=
      size_congr (fun i hi => by simp [wordRow,Nat.ne_of_lt hi])
    rw [size,old,ih]
    cases b <;> cases c <;> simp [wordRow,distance,Nat.add_comm]

noncomputable def admissible (n r b : Nat) (g : Table) (x : Cube n) : Bool :=
  @ite Bool (Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2)) (Classical.propDecidable _) true false

private theorem admissible_iff (n r b : Nat) (g : Table) (x : Cube n) :
    admissible n r b g x=true ↔ Avoid (n+1) (extend g n (wordRow n x)) (r+2) (b+2) := by
  unfold admissible
  split <;> simp_all

/-- At the two-new-vertex Ramsey threshold, the number of admissible
single-vertex extension neighborhoods is bounded strictly below half of
the full cube whenever the sum of residual clique orders exceeds one. -/
theorem critical_density (n r b : Nat) (g : Table)
    (positive : 0<r+b) (range : r+b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    ((n+n:Nat):Int)*total n (fun x => bit (admissible n r b g x)) ≤
      ((n:Int)+1-((r+b:Nat):Int))*(2:Int)^n := by
  apply family_bound n (r+b) positive range
  intro x y hx hy
  have h:=critical_distance n r b g (wordRow n x) (wordRow n y) threshold
    ((admissible_iff n r b g x).mp hx) ((admissible_iff n r b g y).mp hy)
  rw [word_distance] at h
  omega

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.entries_ofRow
#print axioms Erdos77ExtensionRows.ofRow_entries
#print axioms Erdos77ExtensionRows.word_distance
#print axioms Erdos77ExtensionRows.critical_density
