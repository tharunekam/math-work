module
public import Init.Data.List.FinRange
public import Init.Omega

@[expose] public section
namespace Erdos132.UncappedFrequencyBudget
abbrev Counts := Fin 5 → Nat
def total (f : Counts) : Nat := f 0+f 1+f 2+f 3+f 4
def demand (f : Counts) (skip i : Fin 5) : Nat :=
  if i=skip ∨ f i=0 then 0 else 12-f i
def exhausted (f : Counts) (rest : Nat) : Bool :=
  (List.finRange 5).all fun e=>decide (rest<total (demand f e))
def Rare (f : Counts) (i : Fin 5) : Prop := 0<f i ∧ f i≤11

theorem total_mono {f g : Counts} (le : ∀i,f i≤g i) : total f≤total g := by
  have a:=le 0
  have b:=le 1
  have c:=le 2
  have d:=le 3
  have e:=le 4
  simp only [total]
  omega

theorem increment {f g : Counts} (le : ∀i,f i≤g i) :
    total (fun i=>g i-f i)+total f=total g := by
  have a:=le 0
  have b:=le 1
  have c:=le 2
  have d:=le 3
  have e:=le 4
  simp only [total]
  omega

/-- An observed positive colour that is common at eleven sites costs at
least twelve edges. If every possible single rare exception overruns the
remaining unordered edge budget, the full chart has two distinct rare colours. -/
theorem two_rare (f g : Counts) (rest : Nat) (le : ∀i,f i≤g i)
    (balance : total f+rest=total g) (dead : exhausted f rest=true) :
    ∃ i j : Fin 5,i≠j ∧ Rare g i ∧ Rare g j := by
  classical
  apply Classical.byContradiction
  intro no
  have choose : ∃e : Fin 5,∀i,i≠e → ¬Rare g i := by
    rcases Classical.em (∃e,Rare g e) with some|none
    · obtain ⟨e,one⟩:=some
      exact ⟨e,fun i ne rare=>no ⟨i,e,ne,rare,one⟩⟩
    · exact ⟨0,fun i _ rare=>none ⟨i,rare⟩⟩
  obtain ⟨e,apart⟩:=choose
  have cost (i : Fin 5) : demand f e i≤g i-f i := by
    unfold demand
    split
    · exact Nat.zero_le _
    · rename_i active
      have distinct : i≠e:=fun eq=>active (Or.inl eq)
      have live : f i≠0:=fun zero=>active (Or.inr zero)
      have grows:=le i
      have common:=apart i distinct
      unfold Rare at common
      omega
  have lower:=total_mono cost
  have account:=increment le
  have over:=of_decide_eq_true (List.all_eq_true.mp dead e (List.mem_finRange e))
  omega
end Erdos132.UncappedFrequencyBudget
#print axioms Erdos132.UncappedFrequencyBudget.two_rare
