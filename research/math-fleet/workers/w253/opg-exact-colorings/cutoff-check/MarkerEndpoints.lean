import Init.Omega
import Init.Data.Nat.Lemmas

namespace Erickson.MarkerCutoff

/-- The same arithmetic witness predicate used by the W253 triangle transfer. -/
def Witness (c m : Nat) : Prop :=
  ∃ p L e d : Nat, 0 < p ∧ L%2=1 ∧ d ≤ L ∧ c=p*(3*L+e)+d+1 ∧
    3*L+e+d+1 < m ∧ p*(L+e)+d+1 < m ∧ ∀ i, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d

private def Test (c m : Nat) : Prop :=
  ∀ p : Fin 281, 2 ≤ p.val →
  ∀ d : Fin ((c-1)/(3*p.val+1)+1), p.val ∣ c-1-d.val →
  ∃ q : Fin 11, 2 ≤ q.val ∧ q.val ≤ p.val ∧ q.val ∣ m-1-d.val

private instance (c m : Nat) : Decidable (Test c m) := by unfold Test; infer_instance

private theorem noWitness {c m : Nat} (cap : c ≤ 841) (order : m ≤ c) (tested : Test c m) :
    ¬ Witness c m := by
  rintro ⟨p,L,e,d,hp,odd,hd,colors,fewLeft,_,reject⟩
  have two : 2 ≤ p := by
    by_cases h : p=1
    · simp only [h,Nat.one_mul] at colors
      omega
    · omega
  have size : 3 ≤ 3*L+e := by omega
  have count := Nat.mul_le_mul_left p size
  have small : p < 281 := by
    rw [Nat.mul_comm p 3] at count
    omega
  have maxD : d*(3*p+1) ≤ c-1 := by
    calc
      d*(3*p+1) = p*(3*d)+d := by
        rw [Nat.mul_add,Nat.mul_one]
        congr 1 <;> ac_rfl
      _ ≤ p*(3*L+e)+d := Nat.add_le_add_right (Nat.mul_le_mul_left p (by omega)) d
      _ = c-1 := by omega
  have capD := (Nat.le_div_iff_mul_le (by omega : 0 < 3*p+1)).mpr maxD
  have divides : p ∣ c-1-d := ⟨3*L+e, by omega⟩
  obtain ⟨q,hq,hp',bad⟩ := tested ⟨p,small⟩ two ⟨d,by omega⟩ divides
  exact reject q.val hq hp' bad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lastEven : ¬ Witness 840 420 :=
  noWitness (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem lastOdd : ¬ Witness 841 421 :=
  noWitness (by decide) (by decide) (by decide +kernel)

#print axioms lastEven
#print axioms lastOdd

end Erickson.MarkerCutoff
