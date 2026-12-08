import RowScan
namespace PentominoOddException
open PentominoRowScan (successors)

def holes (k : Nat) := if k=1 then 1 else if k=2 then 96 else 0

def profile (x y : Nat) : Prop := (x=1 ∧ y=0) ∨ (x=2 ∧ (y=5 ∨ y=6))

private theorem mask_small : ∀ (k : Fin 22) (y : Fin 15),
    ((holes k.val).testBit y.val=true ↔ profile k.val y.val) := by
  unfold profile
  decide +kernel

theorem mask_profile {k y : Nat} (hk : k<22) (hy : y<15) :
    (holes k).testBit y=true ↔ profile k y := mask_small ⟨k,hk⟩ ⟨y,hy⟩

theorem mask_bound (k : Nat) : holes k<2^15 := by
  unfold holes; split <;> (try split) <;> decide

def fronts : Nat → List Nat
  | 0 => [0]
  | k+1 => ((fronts k).flatMap (fun s => successors 15 s (holes k))).eraseDups

theorem follows {front : Nat→Nat} (initial : front 0=0)
    (step : ∀ k<22, front (k+1)∈successors 15 (front k) (holes k)) :
    ∀ k≤22, front k∈fronts k := by
  intro k
  induction k with
  | zero => intro _; simp [fronts,initial]
  | succ k ih =>
    intro h
    simp only [fronts,List.mem_eraseDups,List.mem_flatMap]
    exact ⟨front k,ih (by omega),step k (by omega)⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem empty22 : fronts 22=[] := by decide +kernel

theorem excluded (front : Nat→Nat) (initial : front 0=0)
    (step : ∀ k<22, front (k+1)∈successors 15 (front k) (holes k)) : False := by
  have bad := follows initial step 22 (Nat.le_refl _)
  rw [empty22] at bad
  exact List.not_mem_nil bad

end PentominoOddException
#print axioms PentominoOddException.empty22
#print axioms PentominoOddException.excluded
