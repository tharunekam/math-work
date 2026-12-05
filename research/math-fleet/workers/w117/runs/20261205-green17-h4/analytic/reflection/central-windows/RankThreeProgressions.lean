import RankThree
import GroupsGap

/-! Three distinct original 17-progressions with independent residue signatures of their chosen red hits. -/
namespace Green17Mirror280.Groups
open Green17Mirror280 Green17Dyadic

private theorem independent_objects {α : Type} (key : α → Fin 7) (P : α → Prop)
    (hit : ∀g, ∃ x, (masks3 g).testBit (key x).val=true ∧ P x) :
    ∃ a b c, P a ∧ P b ∧ P c ∧ key a≠key b ∧ key c≠key a ∧ key c≠key b ∧
      signature (key c) ≠ (signature (key a) ^^^ signature (key b)) := by
  obtain ⟨a,_,ha⟩ := hit 0
  obtain ⟨g,avoid⟩ := separator (key a) (key a)
  obtain ⟨b,bg,hb⟩ := hit g
  have ab := (avoid (key b) bg).1
  obtain ⟨h,gate⟩ := separator (key a) (key b)
  obtain ⟨c,ch,hc⟩ := hit h
  exact ⟨a,b,c,ha,hb,hc,Ne.symm ab,gate (key c) ch⟩

noncomputable def redIndex (r : Fin 278 → Bool) (p : Nat × Nat) : Fin 17 := by
  classical
  exact if h : ∃ j : Fin 17, bit r (p.1+j.val*p.2)=true then Classical.choose h else 0

noncomputable def redSite (r : Fin 278 → Bool) (p : Nat × Nat) : Nat := p.1+(redIndex r p).val*p.2
noncomputable def redResidue (r : Fin 278 → Bool) (p : Nat × Nat) : Fin 7 :=
  ⟨(min (redSite r p) (277-redSite r p))%7,Nat.mod_lt _ (by decide)⟩

private theorem redIndexHit (r : Fin 278 → Bool) (p : Nat × Nat)
    (h : ∃ j : Fin 17, bit r (p.1+j.val*p.2)=true) : bit r (redSite r p)=true := by
  classical
  simpa only [redSite,redIndex,dif_pos h] using (Classical.choose_spec h)

def redProgression (r : Fin 278 → Bool) (p : Nat × Nat) : Prop :=
  0<p.2 ∧ p.1+16*p.2<278 ∧ bit r (redSite r p)=true ∧ bit r (277-redSite r p)=false

theorem three_original_progressions (checks : ∀g, (original (masks3 g) false).Unsat)
    (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r) (bad : ¬Conclusion r) :
    ∃ a b c : Nat × Nat, redProgression r a ∧ redProgression r b ∧ redProgression r c ∧
      redResidue r a≠redResidue r b ∧ redResidue r c≠redResidue r a ∧ redResidue r c≠redResidue r b ∧
      signature (redResidue r c) ≠ (signature (redResidue r a) ^^^ signature (redResidue r b)) := by
  apply independent_objects (redResidue r) (redProgression r)
  intro g
  obtain ⟨a,d,hd,fit,someRed,allRed⟩ := group_gap (checks g) r red blue (by intro h;contradiction) bad
  let p : Nat × Nat := (a,d)
  have hit : bit r (redSite r p)=true := redIndexHit r p someRed
  have member := allRed (redIndex r p) hit
  let n:=redSite r p
  have small : min n (277-n)<139 := by
    rcases Nat.le_total n (277-n) with x|x
    · rw [Nat.min_eq_left x];omega
    · rw [Nat.min_eq_right x];omega
  let i : Fin 139 := ⟨min n (277-n),small⟩
  have test : (masks3 g).testBit i.val=true := member.1
  refine ⟨p,?_,hd,fit,hit,member.2⟩
  exact (periodic g i).symm.trans test

#print axioms three_original_progressions
end Green17Mirror280.Groups
