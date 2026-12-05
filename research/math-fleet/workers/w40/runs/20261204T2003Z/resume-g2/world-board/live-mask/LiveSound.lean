import LiveCore
namespace W40Live
open W40PackedBoard W40Joint W40WaveTape
def live (b : Board) := mask ^^^ (conflicts b 1040 &&& mask)
def advance {rs : List W40SharedWorlds.Region} (old : State rs) (u page len : Nat)
    (next : {b : Board // W40TrieFastSweep.sweepFast ((W40RiceTape.span page len).map read) u old.val = b}) :
    State rs := ⟨next.val, by
      intro v r fits rows
      rw [← next.property, W40TrieFastSweep.sweepFast_eq]
      apply sweep_good _ _ (old.property v r fits rows)
      intro c hc
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
      exact rows j⟩

def Extends (s t : Board) : Prop := ∀ l r, (col s l).testBit r = true → (col t l).testBit r = true
private theorem push_extends (s : Board) (l : Lit) (n : Nat) : Extends s (put s l n) := by
  intro q r h
  change (W40MaskTrie.get s.bits (key q)).testBit r = true at h
  unfold put
  split
  · exact h
  · split
    · exact h
    · simp only [col, W40MaskTrie.get_add]
      by_cases e : key q = key l
      · rw [e] at h
        simp [e, Nat.testBit_or, h]
      · simp [e, h]
private theorem visit_extends (snapshot : Board) (m : Nat) (seen xs : List Lit) (b : Board) :
    Extends b (visit snapshot m seen xs b) := by
  induction xs generalizing seen b with
  | nil => exact fun _ _ h => h
  | cons l xs ih =>
    intro q r h
    exact ih _ _ q r (push_extends b l _ q r h)
theorem sweep_extends (rows : List (List Lit)) (m : Nat) (b : Board) :
    Extends b (W40TrieFastSweep.sweepFast rows m b) := by
  rw [W40TrieFastSweep.sweepFast_eq]
  induction rows generalizing b with
  | nil => exact fun _ _ h => h
  | cons c cs ih => exact fun q r h => ih _ q r (visit_extends b m [] c b q r h)
theorem conflicts_persist {a b : Board} (h : Extends a b) (n r : Nat)
    (hit : (conflicts a n).testBit r = true) : (conflicts b n).testBit r = true := by
  induction n with
  | zero => simp [conflicts] at hit
  | succ n ih =>
    simp only [conflicts,Nat.testBit_or,Bool.or_eq_true,conflict,Nat.testBit_and,Bool.and_eq_true] at hit ⊢
    rcases hit with old | ⟨f,t⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨h _ _ f,h _ _ t⟩
end W40Live
#print axioms W40Live.advance
#print axioms W40Live.conflicts_persist
