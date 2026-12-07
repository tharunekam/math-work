import AnchorFields
import AnchoredDeck

namespace Erdos132.AnchorFields
open Erdos132.AnchoredDeck

def readCard (w : Nat) : Fields := ⟨signature w, edge w⟩

def CanonicalOld (w : Nat) : Prop :=
  packed 5 60 (readCard w) = w ∧ packed 4 40 (readCard w) = prefixCard w

def GoodJoin (a b h : Nat) : Prop :=
  Agrees 6 (readCard (join a b h)) (joined (readCard a) (readCard b) h)

def Closed (old fresh : List Nat) : Prop :=
  ∀ a ∈ old, ∀ b ∈ old, prefixCard a = prefixCard b → signature a 4 < signature b 4 →
    ∀ h, h<5 → (∀ i, i<6 → deletion (join a b h) i ∈ old) → join a b h ∈ fresh

/-- If each five-exterior deletion is represented by a stored nine-site card,
the six exterior sites give a stored ten-site card with every observed field preserved.
The input lists need only their finite codec identities and deletion-completeness certificates. -/
theorem six_from_five (old fresh : List Nat) (g : Fields) (ordered : g.key 4 < g.key 5)
    (color : g.hue 4 5 < 5)
    (oldReads : ∀ w ∈ old, CanonicalOld w)
    (joins : ∀ a ∈ old, ∀ b ∈ old, prefixCard a = prefixCard b →
      signature a 4 < signature b 4 → ∀ h, h<5 → GoodJoin a b h)
    (closed : Closed old fresh)
    (faces : ∀ i, i<6 → ∃ w ∈ old, Agrees 5 (readCard w) (deleted g i)) :
    ∃ t ∈ fresh, Agrees 6 (readCard t) g := by
  obtain ⟨a,ha,haFields⟩ := faces 5 (by decide)
  obtain ⟨b,hb,hbFields⟩ := faces 4 (by decide)
  have same := first_four_of_two_faces haFields hbFields
  have shared : prefixCard a = prefixCard b :=
    (oldReads a ha).2.symm.trans ((pack_agrees same 40).trans (oldReads b hb).2)
  have ka : signature a 4 = g.key 4 := by
    simpa only [readCard,deleted,erase,if_pos (by decide : 4<5)] using haFields.1 4 (by decide)
  have kb : signature b 4 = g.key 5 := by
    simpa only [readCard,deleted,erase,if_neg (by decide : ¬4<4)] using hbFields.1 4 (by decide)
  have lt : signature a 4 < signature b 4 := by rw [ka,kb]; exact ordered
  let h := g.hue 4 5
  let t := join a b h
  have data : Agrees 6 (readCard t) g :=
    Agrees.trans (joins a ha b hb shared lt h color) (joined_agrees haFields hbFields)
  have every (d : Nat) (hd : d<6) : deletion t d ∈ old := by
    obtain ⟨w,hw,wd⟩ := faces d hd
    have hwd := (erase_agrees data d).trans wd.symm
    have eq : deletion t d = w := (pack_agrees hwd 60).trans (oldReads w hw).1
    rw [eq]
    exact hw
  exact ⟨t,closed a ha b hb shared lt h color every,data⟩

end Erdos132.AnchorFields
#print axioms Erdos132.AnchorFields.six_from_five
