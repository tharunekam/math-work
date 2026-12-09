module
prelude
public import Repeated41ForestPartition
import Init.Data.List.Nat.Prod
import Init.Data.List.Nat.Sum
import Init.Omega

public section
namespace Repeated41ForestSplit

private theorem sum_perm {P Q : List Nat} (h : P.Perm Q) : P.sum = Q.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y zs => simp [Nat.add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

theorem weight_known {w : Nat → Nat} {P K R : List Nat} (h : P.Perm (K++R)) :
    weight w K ≤ weight w P := by
  have h' := sum_perm (h.map w)
  simp only [List.map_append, List.sum_append] at h'
  unfold weight
  omega

/-- For two forest covers, the local successor factorizations and the two
root products imply both strict intervals and the known binary-width bound. -/
theorem from_forests {S T rootsS rootsT KS KT RS RT : List Nat} {a e : Nat}
    {w v : Nat → Nat} {children : Nat → List Nat}
    (coverS : S.Perm (rootsS++S.flatMap children)) (coverT : T.Perm (rootsT++T.flatMap children))
    (rowsS : ∀ p ∈ S, p+1 = 2^(w p)*41^(v p)*(children p).prod)
    (rowsT : ∀ p ∈ T, p+1 = 2^(w p)*41^(v p)*(children p).prod)
    (binRoot : rootsS.prod=2^a+1) (repRoot : 2*rootsT.prod=41^e+1)
    (binWidth : a=weight w S+weight w T) (repWidth : e=weight v S+weight v T)
    (positiveS : 0<S.prod) (positiveT : 0<T.prod)
    (knownS : S.Perm (KS++RS)) (knownT : T.Perm (KT++RT)) :
    let D := weight v S
    let b := weight w T + 1
    41^D*num KT < 2^b*KT.prod ∧ 2^b*num KS < 2*41^D*KS.prod ∧
      b-1+weight w KS ≤ a := by
  have hS := cancel coverS rowsS
  rw [binRoot] at hS
  have hT := congrArg (fun x => 2*x) (cancel coverT rowsT)
  have rep : (41^e+1)*num T = 2^(weight w T+1)*41^(weight v T)*T.prod := by
    rw [←repRoot, Nat.pow_succ]
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hT
  have h := known_intervals knownS knownT positiveS positiveT (full_intervals hS rep binWidth repWidth)
  have low := weight_known (w := w) knownS
  refine ⟨h.1,h.2,?_⟩
  change (weight w T+1)-1+weight w KS ≤ a
  rw [Nat.add_sub_cancel,binWidth,Nat.add_comm (weight w S)]
  exact Nat.add_le_add_left low _

end Repeated41ForestSplit
