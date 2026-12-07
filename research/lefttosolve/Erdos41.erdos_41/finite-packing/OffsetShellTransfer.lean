module

prelude
public import MovingShellTransfer

@[expose] public section
namespace Erdos41.OffsetShellTransfer
open RankIntervals

/-- A bin test excludes a bound on an entire rank shell once the bin
value caps dominate the displaced rational cubic height at their upper ranks. -/
theorem violate (J p q delta : Nat) (R V : Nat → Nat) (qpos : 0<q)
    (down : ∀j k,j≤k → k≤J → R k≤R j) (covers : ∀j<J,p*(R j+delta)^3≤q*V j)
    (image : Nat → Nat)
    (forbid : (∀i∈ranks R J,∀k∈ranks R J,image i=image k → i=k) →
      ListTripleBridge.Unique (fun x => x∈(ranks R J).map image) →
      ¬(∀j<J,∀i∈members R j,image i≤V j))
    (inj : ∀i j,R J<i → i≤R 0 → R J<j → j≤R 0 → image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => ∃i,R J<i ∧ i≤R 0 ∧ image i=x)) :
    ∃i,R J<i ∧ i≤R 0 ∧ p*(i+delta)^3<q*image i := by
  have limits (i j : Nat) (hj : j<J) (hi : i∈members R j) : R J<i ∧ i≤R 0 := by
    obtain ⟨l,r⟩ := (RankIntervals.mem R j i).mp hi
    have floor := down (j+1) J (by omega) (Nat.le_refl _)
    have ceil := down 0 j (Nat.zero_le _) (by omega)
    omega
  have whole (i : Nat) (hi : i∈ranks R J) : R J<i ∧ i≤R 0 := by
    obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hi
    exact limits i j (List.mem_range.mp hj) mem
  have site (x : Nat) (hx : x∈(ranks R J).map image) : ∃i,R J<i ∧ i≤R 0 ∧ image i=x := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hx
    exact ⟨i,(whole i hi).1,(whole i hi).2,eq⟩
  have forbidden := forbid
    (fun i hi k hk => inj i k (whole i hi).1 (whole i hi).2 (whole k hk).1 (whole k hk).2)
    (fun xs ys hx hy nx ny eq => unique xs ys (fun x h => site x (hx x h))
      (fun x h => site x (hy x h)) nx ny eq)
  apply Classical.byContradiction
  intro no
  apply forbidden
  intro j hj i hi
  obtain ⟨l,r⟩ := limits i j hj hi
  have cap : q*image i≤p*(i+delta)^3 := by
    by_cases h : q*image i≤p*(i+delta)^3
    · exact h
    · exact False.elim (no ⟨i,l,r,by omega⟩)
  have bound := Nat.mul_le_mul_left p (Nat.pow_le_pow_left (Nat.add_le_add_right ((RankIntervals.mem R j i).mp hi).2 delta) 3)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans cap (Nat.le_trans bound (covers j hj))) qpos

end Erdos41.OffsetShellTransfer
#print axioms Erdos41.OffsetShellTransfer.violate
