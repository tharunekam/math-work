import BilinearTable
import ProjectiveFieldBarrier

/-! Infinitely many complete Erdős 552 degree bands exclude affine lifts
with any biadditive table of the indicated order. -/
namespace Ramsey552.BilinearSchedule
open Lean.Grind PrincipalColors BilinearTable GroupScalar

theorem dense {q t k:Nat} {A:Type u} {C:Type v} [IntModule A] [IntModule C] (N:Numbering A q)
    (two:2≤q) (nonpower:∀ p,Prime p→∀ d,q≠p^d)
    (B:Map A C) (L M:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E]
    (kt:k≤t) (tq:t≤q) (density:3*q<4*k)
    (degree:∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) : Repeated B L M E := by
  obtain ⟨r,s,R,S,size,hr,hs,forward,_⟩:=colors N two nonpower B
  have row:=Nat.mul_le_mul_left r hs
  have col:=Nat.mul_le_mul_right s hr
  rw [Nat.mul_comm r 2] at row
  exact DenseTable.witness (0:C) (·+·) (·-·) (fun _=>by grind) (fun _ _=>by grind)
    (fun i j=>B.value (L i) (M j)) E (fun i=>R (L i)) (fun j=>S (M j))
    (fun i j u v=>forward _ _ _ _) (by omega) (by omega) degree

theorem uncovered (a b c K:Nat):
    ∃ k,K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ (n q t:Nat) (A:Type u) (C:Type v)
      [IntModule A] [IntModule C] (_N:Numbering A q), (k+c+1)^2≤n → n<(k+c+3)^2 →
      (k+1-a)*q≤n → n≤(q+b)^2 → k≤t → t≤q →
      ∀ (B:Map A C) (L M:Fin t→A) (E:Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i,k≤(List.finRange t).countP (fun j=>decide (E i j))) → Repeated B L M E := by
  let T:=K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩:=ProjectiveFieldBarrier.uncovered a b c T
  dsimp only [T] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n q t A C _ _ N lo hi start stop kt tq B L M E _ degree
  have bound:=ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact dense N (by omega) (fun p hp d=>none n q lo hi start stop p d hp) B L M E kt tq (by omega) degree

#print axioms dense
#print axioms uncovered
end Ramsey552.BilinearSchedule
