import EisensteinSparseCounts
import EisensteinTerminalGrade

namespace Erdos132.EisensteinTerminalCount

open Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily Erdos132.EisensteinGradePartners
open Erdos132.EisensteinTerminalGrade Erdos132.EisensteinCrossCounts Erdos132.EisensteinSparseCounts

theorem terminal_norm_iff (w v : List Bool) (len : w.length=v.length) (s t : Tip) :
    normSq (encode w s) (encode v t)=3^w.length ↔ w=v ∧ s≠t := by
  constructor
  · intro eq
    have ref := equilateral w .origin .unit (by decide)
    have refpos := norm_positive (encode w .origin) (encode w .unit)
      (fun h => (by decide : Tip.origin≠.unit) (encode_unique w w _ _ rfl h).2)
    rw [ref] at refpos
    have ng : normSq (encode w s) (encode v t)≠0 := by omega
    have rg := same_word_grade w .origin .unit (by decide)
    rw [ref] at rg
    have g := (congrArg grade eq).trans rg
    have words_eq := (final_grade_iff w v s t len ng).mp g
    refine ⟨words_eq,?_⟩
    intro st
    apply ng
    simp [words_eq,st,normSq]
  · rintro ⟨rfl,st⟩
    exact equilateral w s t st

theorem block_terminal (w v : List Bool) (len : w.length=v.length) :
    blockCount w v (3^w.length)=if w=v then 6 else 0 := by
  by_cases eq : w=v
  · subst v
    simp [blockCount,tipPairs,terminal_norm_iff w w rfl]
  · simp [blockCount,tipPairs,terminal_norm_iff w v len,eq]

private theorem sum_indicator {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α) (C : Nat) : (xs.map (fun x => if p=x then C else 0)).sum=if p∈xs then C else 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    by_cases pa : p=a
    · subst a; simp [ih tail,ne]
    · simp [ih tail,pa]

theorem terminal_row (m : Nat) (w : List Bool) (hw : w.length=m) :
    rowCount (words m) w (3^m)=6 := by
  have equal : (words m).map (fun v => blockCount w v (3^m))=
      (words m).map (fun v => if w=v then 6 else 0) := by
    apply List.map_congr_left
    intro v hv
    rw [←hw]
    exact block_terminal w v (hw.trans (words_entry hv).symm)
  have mem : w∈words m := hw ▸ words_complete w
  unfold rowCount
  rw [equal,sum_indicator _ (words_nodup m)]
  simp [mem]

private theorem sum_constant {α : Type} (xs : List α) (f : α → Nat) (C : Nat)
    (hc : ∀ x∈xs, f x=C) : (xs.map f).sum=C*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := hc a (by simp)
    have tail := ih (fun x hx => hc x (by simp [hx]))
    simp [first,tail,Nat.mul_succ,Nat.add_comm]

/-- The terminal side occurs in exactly 3·2^m unordered pairs. -/
theorem terminal_count (m : Nat) : orientedCount m (3^m)/2=3*2^m := by
  have cnt := sum_constant (words m) (fun w => rowCount (words m) w (3^m)) 6
    (fun w hw => terminal_row m w (words_entry hw))
  rw [words_length] at cnt
  unfold orientedCount
  omega

end Erdos132.EisensteinTerminalCount

#print axioms Erdos132.EisensteinTerminalCount.terminal_count
