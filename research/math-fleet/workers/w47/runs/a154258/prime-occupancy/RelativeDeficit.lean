module

prelude
public import EveryPrefixNear
public import Init.Data.Int.Pow
import Init.ByCases

@[expose] public section
namespace A154258.Multiplicity.Core

private theorem square_step (n : Nat) (hn : 3≤n) : (n+1)*(n+1)≤n*n+n*n := by
  have h := Nat.mul_le_mul_right n hn
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem exp_dominates_square (L : Nat) (large : 64≤L) : 1048576*(L*L)≤2^L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le large
  clear large
  induction d with
  | zero => decide
  | succ d ih =>
    have h := Nat.mul_le_mul_left 1048576 (square_step (64+d) (by omega))
    rw [Nat.mul_add 1048576] at h
    change 1048576*((64+d+1)*(64+d+1))≤2^((64+d)+1)
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans h (Nat.add_le_add ih ih)

theorem represented_input_square (X n : Nat) (large : 64≤X.log2)
    (bound : X≤320*X.log2*(n+1)) : X≤n*n := by
  let L := X.log2
  have nonzero : X≠0 := by intro h; subst X; simp at large
  have expo := Nat.le_trans (exp_dominates_square L large) (Nat.log2_self_le nonzero)
  change X≤320*L*(n+1) at bound
  have nlarge : 640*L≤n := by
    by_cases h : 640*L≤n
    · exact h
    · have htop := Nat.mul_le_mul_left (320*L) (show n+1≤640*L by omega)
      have eq : 320*L*(640*L)=204800*(L*L) := by
        rw [←Nat.mul_assoc (320*L) 640 L,Nat.mul_right_comm 320 L 640]
        exact Nat.mul_assoc 204800 L L
      rw [eq] at htop
      have pos := Nat.mul_pos (show 0<L by dsimp [L]; omega) (show 0<L by dsimp [L]; omega)
      omega
  have hn : 0<n := by change 64≤L at large; omega
  calc
    X ≤ 320*L*(n+1) := bound
    _ ≤ 320*L*(2*n) := Nat.mul_le_mul_left _ (by omega)
    _ = 640*L*n := by rw [←Nat.mul_assoc (320*L) 2 n,Nat.mul_right_comm 320 L 2]
    _ ≤ n*n := Nat.mul_le_mul_right n nlarge

theorem relative_deficit {X n p k : Nat} (large : 64≤X.log2)
    (bound : X≤320*X.log2*(n+1)) (near : (n-p)^(2*k)≤X) : (n-p)^k≤n := by
  have h := Nat.le_trans near (represented_input_square X n large bound)
  rw [Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two] at h
  exact Nat.mul_self_le_mul_self_iff.mp h

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.exp_dominates_square
#print axioms A154258.Multiplicity.Core.relative_deficit
