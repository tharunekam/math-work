prelude
import RamseyCriticalRows

namespace Erdos77CliqueIndependence

open Erdos77ExtensionRows (Table Mask size Monochrome)

def meetSize : Nat → Mask → Mask → Nat
  | 0,_,_ => 0
  | n+1,s,t => meetSize n s t+(if s n && t n then 1 else 0)
def freeSize : Nat → Mask → Mask → Nat
  | 0,_,_ => 0
  | n+1,s,t => freeSize n s t+(if s n || t n then 0 else 1)

theorem sizes (n : Nat) (s t : Mask) :
    size n s+size n t+freeSize n s t=n+meetSize n s t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases a:s n <;> cases b:t n <;> simp [size,meetSize,freeSize,a,b] <;> omega

private theorem meet_member (n : Nat) (s t : Mask) (positive : 0<meetSize n s t) :
    ∃i,i<n ∧ s i=true ∧ t i=true := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ positive).elim
  | succ n ih =>
    cases a:s n <;> cases b:t n
    all_goals first
    | exact ⟨n,by omega,a,b⟩
    | obtain ⟨i,hi,l,r⟩:=ih (by simpa [meetSize,a,b] using positive); exact ⟨i,by omega,l,r⟩

/-- A red and a blue clique share at most one vertex in an actual
two-color edge table. -/
theorem opposite_intersection (n : Nat) (G : Table) (s t : Mask)
    (red : Monochrome n G true s) (blue : Monochrome n G false t) : meetSize n s t≤1 := by
  induction n with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
    have prev:=ih (fun i hi j hj => red i (by omega) j hj) (fun i hi j hj => blue i (by omega) j hj)
    cases a:s n <;> cases b:t n
    all_goals first
    | simpa [meetSize,a,b] using prev
    | have empty : meetSize n s t=0 := by
        apply Classical.byContradiction
        intro nz
        obtain ⟨i,hi,si,ti⟩:=meet_member n s t (by omega)
        have re:=red n (by omega) i hi a si
        have bl:=blue n (by omega) i hi b ti
        simp_all
      simp [meetSize,a,b,empty]

end Erdos77CliqueIndependence

#print axioms Erdos77CliqueIndependence.sizes
#print axioms Erdos77CliqueIndependence.opposite_intersection
