module
prelude
public import MovingSignedScaleCount
public import MovingSignedRanges
public import MovingRankTransfer

@[expose] public section
namespace Erdos41.MovingSignedIndexPacking
open CrossingHorizon MovingSignedCells MovingSignedGrid MovingSignedRanges MovingRankTransfer WideDyadicHarmonic

def doublings (v : Nat → Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if 2*v n≤v (n+1) then n::doublings v n else doublings v n

theorem mem {v : Nat → Nat} {n j : Nat} :
    j∈doublings v n ↔ j<n ∧ 2*v j≤v (j+1) := by
  induction n with
  | zero => simp [doublings]
  | succ n ih =>
    by_cases h : 2*v n≤v (n+1)
    · rw [doublings,if_pos h,List.mem_cons,ih]; constructor
      · rintro (rfl | ⟨lt,hj⟩)
        · exact ⟨by omega,h⟩
        · exact ⟨by omega,hj⟩
      · rintro ⟨lt,hj⟩
        by_cases eq : j=n
        · exact Or.inl eq
        · exact Or.inr ⟨by omega,hj⟩
    · rw [doublings,if_neg h,ih]
      constructor
      · rintro ⟨lt,hj⟩; exact ⟨by omega,hj⟩
      · rintro ⟨lt,hj⟩
        have ne : j≠n := fun eq => h (eq ▸ hj)
        exact ⟨by omega,hj⟩

theorem nodup (v : Nat → Nat) (n : Nat) : (doublings v n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    by_cases h : 2*v n≤v (n+1)
    · rw [doublings,if_pos h,List.nodup_cons]
      exact ⟨fun hb => Nat.lt_irrefl n (mem.mp hb).1,ih⟩
    · rwa [doublings,if_neg h]

theorem length (v : Nat → Nat) (n : Nat) : (doublings v n).length=MovingRankDoublings.goodCount v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : 2*v n≤v (n+1)
    · simp only [doublings,MovingRankDoublings.goodCount,if_pos h,List.length_cons,ih]
    · simp only [doublings,MovingRankDoublings.goodCount,if_neg h,Nat.add_zero,ih]

theorem budget (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (b t B : Nat) (bp : 0<b) (tp : 0<t) (Bp : 0<B) (xs : List Nat) (nd : xs.Nodup)
    (sub : ∀j∈xs,j∈doublings (value f b t) (2*t))
    (small : ∀j∈xs,∀i,2*scale b t j≤i → i<8*scale b t j →
      f (i+1)≤f i+B*(scale b t j*scale b t j)) : xs.length≤2*B := by
  let s := scale b t
  let ms := xs.map s
  have inj (i j : Nat) (eq : s i=s j) : i=j := by
    have posi := positive bp t i
    have posj := positive bp t j
    by_cases a : i<j
    · have e := separated b t i j a; change scale b t i=scale b t j at eq; omega
    · by_cases z : j<i
      · have e := separated b t j i z; change scale b t i=scale b t j at eq; omega
      · omega
  have nds : ms.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro i j ne eq; exact ne (inj i j eq)
  have used := weighted xs (List.range (2*t)) id (fun i => s i*s i) (fun i => s i*s i) nd
    (fun j hj => List.mem_range.mpr (mem.mp (sub j hj)).1) (fun _ _ _ _ eq => eq) (fun _ _ => Nat.le_refl _)
  have within : measure ms (fun x => x*x)≤width b t := by
    rw [StretchSums.map]
    exact Nat.le_trans used (area bp tp)
  have enough := MovingSignedScaleCount.few f inc valid (width b t) B
    (Nat.pow_pos (Nat.mul_pos bp (Nat.pow_pos (by decide)))) Bp ms nds
    (by
      intro x hx y hy diff
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      by_cases lt : i<j
      · have geom := separated b t i j lt; change 3*scale b t i≤2*scale b t j ∨ _; exact Or.inl (by omega)
      · have ne : i≠j := fun h => diff (congrArg s h)
        have geom := separated b t j i (by omega)
        change _ ∨ 3*scale b t j≤2*scale b t i
        exact Or.inr (by omega))
    within (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have pos := positive bp t j
      exact ⟨pos,Nat.mul_pos Bp (Nat.mul_pos pos pos),above_window f inc valid bp t j,
        (doubles f b t j).mp (mem.mp (sub j hj)).2,small j hj⟩)
  simpa only [ms,List.length_map] using enough

end Erdos41.MovingSignedIndexPacking
#print axioms Erdos41.MovingSignedIndexPacking.length
#print axioms Erdos41.MovingSignedIndexPacking.budget
