module
prelude
public import Repeated41ForestValuations
public import Repeated41ForestGroups
import Init.Data.List.Perm
import Init.Data.List.Nat.Prod
import Init.RCases
import Init.Omega

public section
namespace Repeated41ForestSplit

private theorem prod_perm {P Q : List Nat} (h : P.Perm Q) : P.prod=Q.prod := by
  induction h with
  | nil => rfl
  | cons p _ ih => simp [ih]
  | swap p q _ => simp [Nat.mul_left_comm]
  | trans _ _ i j => exact i.trans j

/-- The unitary balance, ordinary prime factorization rows, and complete supplier
cover suffice for the known-prime dyadic interval. The two valuation sums and
both forest cancellations are derived within the proof. -/
theorem from_global {P K R rootsS rootsT : List Nat} {a e M : Nat}
    {w v : Nat → Nat} {children : Nat → List Nat} {source : Nat → Supplier}
    (globalCover : P.Perm ((rootsS++rootsT)++P.flatMap children))
    (known : P.Perm (K++R)) (pos : ∀ p ∈ P, 0<p) (maxP : ∀ p ∈ P, p≤M)
    (rows : ∀ p ∈ P, p+1=2^(w p)*41^(v p)*(children p).prod)
    (fromS : ∀ p ∈ rootsS, source p = .binary)
    (fromT : ∀ p ∈ rootsT, source p = .repeated)
    (fromParent : ∀ p ∈ P, ∀ q ∈ children p, source q = .ordinary p ∧ q<p)
    (binRoot : rootsS.prod = 2^a+1) (repRoot : 2*rootsT.prod = 41^e+1)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    let side := binarySide M source
    let D := weight v (P.filter side)
    let b := weight w (P.filter (fun p => !(side p))) + 1
    41^D*num (K.filter (fun p => !(side p))) < 2^b*(K.filter (fun p => !(side p))).prod ∧
      2^b*num (K.filter side) < 2*41^D*(K.filter side).prod ∧ b-1+weight w (K.filter side) ≤ a := by
  let side := binarySide M source
  let other := fun p => !(side p)
  let S := P.filter side
  let T := P.filter other
  have hr1 {p} (hp : p ∈ rootsS) : side p = true := side_binary (fromS p hp)
  have hr2 {p} (hp : p ∈ rootsT) : side p = false := side_repeated (fromT p hp)
  have edge {p q} (hp : p ∈ P) (hq : q ∈ children p) : side q = side p :=
    side_ordinary (fromParent p hp q hq).1 (fromParent p hp q hq).2 (maxP p hp)
  have coverS := partition_cover globalCover (fun _ hp => hr1 hp) (fun _ hp => hr2 hp)
    (fun _ hp _ hq => edge hp hq)
  have swap : (rootsS++rootsT).Perm (rootsT++rootsS) := List.perm_append_comm
  have coverT := partition_cover (globalCover.trans (swap.append_right _))
    (side := other) (fun p hp => by simp [other,hr2 hp]) (fun p hp => by simp [other,hr1 hp])
    (fun p hp q hq => congrArg Bool.not (edge hp hq))
  have rowsS (p) (hp : p ∈ S) := rows p (List.mem_filter.mp hp).1
  have rowsT (p) (hp : p ∈ T) := rows p (List.mem_filter.mp hp).1
  have posS : 0<S.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun p hp => pos p (List.mem_filter.mp hp).1)
  have posT : 0<T.prod := List.prod_pos_iff_forall_pos_nat.mpr (fun p hp => pos p (List.mem_filter.mp hp).1)
  have perm : (S++T).Perm P := List.filter_append_perm side P
  have den : S.prod*T.prod=P.prod := by simpa [List.prod_append] using prod_perm perm
  have top : num S*num T=num P := by simpa [num,List.map_append,List.prod_append] using prod_perm (perm.map (·+1))
  have split := balance
  rw [←top,←den] at split
  have bin := cancel coverS rowsS
  rw [binRoot] at bin
  have tCancel : rootsT.prod*num T = 2^(weight w T)*41^(weight v T)*T.prod := cancel coverT rowsT
  have rep : (41^e+1)*num T=2^(weight w T+1)*41^(weight v T)*T.prod := by
    rw [←repRoot,Nat.pow_succ]
    calc
      (2*rootsT.prod)*num T = 2*(rootsT.prod*num T) := Nat.mul_assoc _ _ _
      _ = 2*(2^(weight w T)*41^(weight v T)*T.prod) := congrArg (fun x => 2*x) tCancel
      _ = _ := by simp only [← Nat.mul_assoc, Nat.mul_comm 2 (2^(weight w T))]
  have widths := recover_widths bin rep posS posT (by simpa [Nat.mul_assoc] using split)
  exact from_forests coverS coverT rowsS rowsT binRoot repRoot widths.1 widths.2 posS posT
    (known_side_perm known side) (known_side_perm known other)

end Repeated41ForestSplit
