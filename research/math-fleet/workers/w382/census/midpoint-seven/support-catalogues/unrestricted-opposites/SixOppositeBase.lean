import Sparse33Logic

namespace Erdos142Interval90.SixSiteOpposites
open Erdos142Interval90.SparseMidpoint

def omittedLeft (w : Nat) := (List.range 45).filter (fun i => !w.testBit i)
def ExcludesTwenty (w : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s 45 w → (List.range 45).countP (fun i => s (45+i)) ≤ 19

private def trimmed (s : Nat → Bool) (w i : Nat) : Bool := if i < 45 then w.testBit i else s i

theorem excluded_of_check {w : Nat} (qty : (List.range 45).countP w.testBit = 21)
    (tree : Cert) (checked : check 90 41 [] w (omittedLeft w) tree = true) : ExcludesTwenty w := by
  intro s free selected
  let t := trimmed s w
  have sub (i : Nat) (chosen : t i = true) : s i = true := by
    by_cases left : i < 45
    · have bit : w.testBit i = true := by simpa [t,trimmed,left] using chosen
      exact (selected i bit).2
    · simpa [t,trimmed,left] using chosen
  have safe : Free t 90 := by
    intro a d hd limit h₀ h₁ h₂ h₃
    exact free a d hd limit (sub _ h₀) (sub _ h₁) (sub _ h₂) (sub _ h₃)
  have known : Known t 90 w := by
    intro i bit
    have hi := (selected i bit).1
    exact ⟨by omega,by simpa [t,trimmed,hi] using bit⟩
  have absent : ∀ i ∈ omittedLeft w, t i = false := by
    intro i member
    obtain ⟨inside,missing⟩ := List.mem_filter.mp member
    have hi := List.mem_range.mp inside
    simpa [t,trimmed,hi] using missing
  have first : (List.range 45).countP t = (List.range 45).countP w.testBit := by
    apply List.countP_congr
    intro i member
    simp [t,trimmed,List.mem_range.mp member]
  have tail : (fun i => t (45+i)) = (fun i => s (45+i)) := by
    funext i
    simp [t,trimmed,show ¬45+i < 45 by omega]
  have total := count_split t 45 45
  rw [tail] at total
  by_contra excess
  have enough : 41 ≤ (List.range 90).countP t := by omega
  obtain ⟨v,impossible,_⟩ := cover_of_check safe (by decide) enough tree w (omittedLeft w) known absent checked
  simp at impossible

#print axioms excluded_of_check
end Erdos142Interval90.SixSiteOpposites
