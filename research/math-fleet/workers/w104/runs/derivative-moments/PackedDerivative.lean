prelude
import FibreMomentCriterion
import Init.Data.BitVec.Lemmas
import Init.Data.List.FinRange
import Init.Data.List.Nat.Pairwise

namespace A401119.PackedDerivative

/-- All n-bit coefficient words for the polynomial basis of a binary field. -/
def words (n : Nat) : List (BitVec n) := (List.finRange (2^n)).map BitVec.ofFin

theorem words_complete {n : Nat} (x : BitVec n) : x ∈ words n := by
  exact List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

theorem words_nodup (n : Nat) : (words n).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange _).imp (fun h e => h (congrArg BitVec.toFin e))

/-- Exact criterion on packed coefficient vectors, including all nonzero input
differences and arbitrary word functions such as powers modulo an irreducible
binary polynomial. All domain and permutation obligations are discharged. -/
theorem criterion {n : Nat} (a : BitVec n) (ha : a ≠ 0#n) (f : BitVec n → BitVec n) :
    let m := fun b => (words n).countP (fun x => decide ((f (x ^^^ a) ^^^ f x) = b))
    let ms := (words n).map m
    (ms.map (fun z => z^3)).sum + 8*(2^n) = 6*(ms.map (fun z => z^2)).sum ↔
      ∀ b, m b ≤ 4 := by
  have length_eq : (words n).length = 2^n := by simp [words]
  have involutive (x : BitVec n) : (x ^^^ a) ^^^ a = x := by simp [BitVec.xor_assoc]
  have free (x : BitVec n) : x ^^^ a ≠ x := by
    intro h
    apply ha
    simpa only [←BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using
      congrArg (fun z => x ^^^ z) h
  have h := FibreMomentCriterion.derivative (BitVec n) (BitVec n) (words n) (words n)
    words_complete words_complete (words_nodup n) (words_nodup n)
    (fun x => x ^^^ a) involutive free BitVec.toNat
    (fun h => BitVec.toNat_inj.mp h) f (· ^^^ ·) BitVec.xor_comm
  simpa only [length_eq] using h

/-- Equality of the third and second collision moments. -/
def momentEquality {n : Nat} (a : BitVec n) (f : BitVec n → BitVec n) : Prop :=
  let m := fun b => (words n).countP (fun x => decide ((f (x ^^^ a) ^^^ f x) = b))
  let ms := (words n).map m
  (ms.map (fun z => z^3)).sum + 8*(2^n) = 6*(ms.map (fun z => z^2)).sum

theorem failure_of_dense_fibre {n : Nat} (a b : BitVec n) (ha : a ≠ 0#n)
    (f : BitVec n → BitVec n)
    (hi : 4 < (words n).countP (fun x => decide ((f (x ^^^ a) ^^^ f x) = b))) :
    ¬ momentEquality a f := by
  intro h
  exact Nat.not_le_of_gt hi ((criterion a ha f).mp h b)

end A401119.PackedDerivative
#print axioms A401119.PackedDerivative.criterion
