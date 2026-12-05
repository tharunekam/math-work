prelude
import RamseyCriticalDensity

namespace Erdos77ExtensionRows

open Erdos77Binary (total total_mono)
open Erdos77BinarySwitch (sum_scale)
open Erdos77CycleGap (bit)

/-- Sum over all labeled undirected Boolean edge tables. The unique table
on zero vertices has weight one. To insert vertex n, independently choose
the Boolean row of its n colors to all previous vertices. -/
def tableSum : Nat → (Table → Int) → Int
  | 0,p => p (fun _ _ => false)
  | n+1,p => tableSum n (fun g => total n (fun x => p (extend g n (wordRow n x))))

private theorem table_mono (n : Nat) (p q : Table → Int) (le : ∀g,p g≤q g) :
    tableSum n p≤tableSum n q := by
  induction n generalizing p q with
  | zero => exact le _
  | succ n ih => exact ih _ _ (fun g => total_mono n (fun x => le (extend g n (wordRow n x))))

private theorem table_scale (n : Nat) (c : Int) (p : Table → Int) :
    tableSum n (fun g => c*p g)=c*tableSum n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change tableSum n (fun g => total n (fun x => c*p (extend g n (wordRow n x))))=_
    have eq (g : Table) := sum_scale n c (fun x => p (extend g n (wordRow n x)))
    rw [funext eq,ih]
    rfl

private theorem has_extend (n k : Nat) (g : Table) (a : Mask) (c : Bool) (h : Has n g c k) :
    Has (n+1) (extend g n a) c k := by
  obtain ⟨s,sz,mono⟩:=h
  let t (i : Nat) := if i=n then false else s i
  have old : size n t=size n s := size_congr (fun i hi => by simp [t,Nat.ne_of_lt hi])
  have tn : t n=false := if_pos rfl
  refine ⟨t,?_,?_⟩
  · rw [size,old,tn,sz]
    simp
  · intro i hi j hj ti tj
    by_cases eq : i=n
    · subst i
      rw [tn] at ti
      contradiction
    · have il : i<n := by omega
      have jl : j<n := by omega
      simpa [extend,eq] using mono i il j hj (by simpa [t,eq] using ti) (by simpa [t,Nat.ne_of_lt jl] using tj)

theorem avoid_old_of_extend (n k l : Nat) (g : Table) (a : Mask)
    (h : Avoid (n+1) (extend g n a) k l) : Avoid n g k l :=
  ⟨fun red => h.1 (has_extend n k g a true red),fun blue => h.2 (has_extend n l g a false blue)⟩

noncomputable def avoidingFlag (n k l : Nat) (g : Table) : Int :=
  @ite Int (Avoid n g k l) (Classical.propDecidable _) 1 0

/-- Number of labeled (k,l)-avoiders on the given vertex order. -/
noncomputable def avoidingCount (n k l : Nat) : Int := tableSum n (avoidingFlag n k l)

private theorem flag_row (n r b : Nat) (g : Table) (x : Erdos77Binary.Cube n) :
    avoidingFlag (n+1) (r+2) (b+2) (extend g n (wordRow n x))=bit (admissible n r b g x) := by
  unfold avoidingFlag bit admissible
  split <;> rfl

/-- A pointwise bound for admissible attachment words yields a comparison
of the complete labeled avoider counts at consecutive vertex orders. -/
theorem adjacent_count_of_row_bound (n r b : Nat) (weight mult : Int)
    (per : ∀g : Table, weight*total n (fun x => bit (admissible n r b g x))≤mult) :
    weight*avoidingCount (n+1) (r+2) (b+2)≤mult*avoidingCount n (r+2) (b+2) := by
  let row (g : Table) := total n (fun x => avoidingFlag (n+1) (r+2) (b+2) (extend g n (wordRow n x)))
  have bound (g : Table) : weight*row g≤mult*avoidingFlag n (r+2) (b+2) g := by
    by_cases ok : Avoid n g (r+2) (b+2)
    · have h:=per g
      rw [show avoidingFlag n (r+2) (b+2) g=1 by simp [avoidingFlag,ok],Int.mul_one]
      simpa only [row,flag_row] using h
    · have zero (x : Erdos77Binary.Cube n) :
          avoidingFlag (n+1) (r+2) (b+2) (extend g n (wordRow n x))=0 := by
        apply if_neg
        exact fun h => ok (avoid_old_of_extend n _ _ g _ h)
      have old : avoidingFlag n (r+2) (b+2) g=0 := if_neg ok
      have z : row g=0 := by
        unfold row
        rw [funext zero]
        have h:=sum_scale n 0 (fun _ => (1:Int))
        simpa only [Int.zero_mul] using h
      rw [old,z,Int.mul_zero,Int.mul_zero]
      exact Int.le_refl _
  change weight*tableSum n row ≤ mult*tableSum n (avoidingFlag n (r+2) (b+2))
  rw [←table_scale,←table_scale]
  exact table_mono n _ _ bound

/-- At the final possible order, the counts of labeled Ramsey avoiders at
adjacent graph sizes obey a sharpened one-vertex insertion bound. -/
theorem adjacent_avoider_count (n r b : Nat) (positive : 0<r+b) (range : r+b≤n+1)
    (threshold : ∀G : Table, Has (n+2) G true (r+2) ∨ Has (n+2) G false (b+2)) :
    ((n+n:Nat):Int)*avoidingCount (n+1) (r+2) (b+2) ≤
      (((n:Int)+1-((r+b:Nat):Int))*(2:Int)^n)*avoidingCount n (r+2) (b+2) :=
  adjacent_count_of_row_bound n r b _ _ (fun g => critical_density n r b g positive range threshold)

end Erdos77ExtensionRows

#print axioms Erdos77ExtensionRows.avoid_old_of_extend
#print axioms Erdos77ExtensionRows.adjacent_avoider_count

#print axioms Erdos77ExtensionRows.adjacent_count_of_row_bound
