import GroupsBridge

/-! Every set of at most two original mirror disagreements misses one of the seven specified binary-character masks. -/
namespace Green17Mirror280.Groups
open Green17Mirror280 Green17Dyadic

def masks3 : Fin 7 → Nat := ![235957687878153738948335601802135714753237,422528882944600881372600961366615117116262,559713585199341427272796078693438207089075,620074854191427267468881930317240366677112,493864928117065965240702422376563123902125,329243285411377310160468281584375415934750,126209926074361302228179507940677242774987]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem avoidance : ∀ (a b : Fin 139), ∃ g : Fin 7,
    (masks3 g).testBit a.val=false ∧ (masks3 g).testBit b.val=false := by decide +kernel

theorem three_of_seven {P : Fin 139 → Prop}
    (hit : ∀ g, ∃ i : Fin 139, (masks3 g).testBit i.val=true ∧ P i) :
    ∃ a b c : Fin 139, a≠b ∧ a≠c ∧ b≠c ∧ P a ∧ P b ∧ P c := by
  obtain ⟨a,_,ha⟩ := hit 0
  obtain ⟨g,ag,_⟩ := avoidance a a
  obtain ⟨b,bg,hb⟩ := hit g
  have ab : a≠b := by rintro rfl; simp_all
  obtain ⟨h,ah,bh⟩ := avoidance a b
  obtain ⟨c,ch,hc⟩ := hit h
  refine ⟨a,b,c,ab,?_,?_,ha,hb,hc⟩
  · rintro rfl; simp_all
  · rintro rfl; simp_all


def residue (i : Fin 139) : Fin 7 := ⟨i.val%7,Nat.mod_lt _ (by decide)⟩
def signature (i : Fin 7) : Nat := 1+i.val

set_option maxRecDepth 100000 in
theorem periodic : ∀ (g : Fin 7) (i : Fin 139),
    (masks3 g).testBit i.val=(masks3 g).testBit (residue i).val := by decide +kernel

theorem separator : ∀ (a b : Fin 7), ∃ g : Fin 7, ∀ c : Fin 7,
    (masks3 g).testBit c.val=true →
      c≠a ∧ c≠b ∧ signature c≠(signature a ^^^ signature b) := by decide +kernel

theorem independent_residues {P : Fin 139 → Prop}
    (hit : ∀ g, ∃ i : Fin 139, (masks3 g).testBit i.val=true ∧ P i) :
    ∃ a b c : Fin 139, P a ∧ P b ∧ P c ∧ residue a≠residue b ∧ residue c≠residue a ∧
      residue c≠residue b ∧ signature (residue c)≠(signature (residue a) ^^^ signature (residue b)) := by
  obtain ⟨a,_,ha⟩ := hit 0
  obtain ⟨g,block⟩ := separator (residue a) (residue a)
  obtain ⟨b,bg,hb⟩ := hit g
  have ba := (block (residue b) ((periodic g b).symm.trans bg)).1
  obtain ⟨h,gate⟩ := separator (residue a) (residue b)
  obtain ⟨c,ch,hc⟩ := hit h
  have nc := gate (residue c) ((periodic h c).symm.trans ch)
  exact ⟨a,b,c,ha,hb,hc,Ne.symm ba,nc⟩

theorem original_three_mismatches (checks : ∀ g, (original (masks3 g) false).Unsat)
    (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r) (bad : ¬Conclusion r) :
    ∃ a b c : Fin 139, a≠b ∧ a≠c ∧ b≠c ∧
      bit r a.val≠bit r (277-a.val) ∧ bit r b.val≠bit r (277-b.val) ∧ bit r c.val≠bit r (277-c.val) := by
  apply three_of_seven
  intro g
  exact group_mismatch (checks g) r red blue (by intro h;contradiction) bad

def distinctClasses (r : Fin 278 → Bool) : Prop :=
  ∃ a b c : Fin 139,
    bit r a.val≠bit r (277-a.val) ∧ bit r b.val≠bit r (277-b.val) ∧ bit r c.val≠bit r (277-c.val) ∧
    residue a≠residue b ∧ residue c≠residue a ∧ residue c≠residue b ∧
    signature (residue c)≠(signature (residue a) ^^^ signature (residue b))

theorem original_classes (checks : ∀g, (original (masks3 g) false).Unsat)
    (r : Fin 278 → Bool) (red : RedFree r) (blue : BlueFree r) (bad : ¬Conclusion r) :
    distinctClasses r := by
  apply independent_residues
  intro g
  exact group_mismatch (checks g) r red blue (by intro h;contradiction) bad

theorem canonical_iff_independent_classes (checks : ∀g, (original (masks3 g) false).Unsat) :
    OMA.R_Green14_W_3_17_R1_H1_R1.H4 ↔
    ∀ r : Fin 278 → Bool, RedFree r → BlueFree r →
      16 ≤ (redPoints r).card → (redPoints r).card ≤ 140 → r 277=false → r 276=false →
      (∃ k : Nat, 261≤k ∧ k≤275 ∧ r (Fin.ofNat 278 k)=true) → distinctClasses r → Conclusion r := by
  constructor
  · intro h r red blue lo hi b p tail _
    exact h r red blue lo hi b p tail
  · intro h r red blue lo hi b p tail
    by_contra bad
    exact bad (h r red blue lo hi b p tail (original_classes checks r red blue bad))

#print axioms canonical_iff_independent_classes

#print axioms three_of_seven
#print axioms independent_residues
#print axioms original_three_mismatches
end Green17Mirror280.Groups
