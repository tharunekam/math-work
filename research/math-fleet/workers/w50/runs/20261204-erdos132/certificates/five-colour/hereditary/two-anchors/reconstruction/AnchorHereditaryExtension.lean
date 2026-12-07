import AnchorFields

namespace Erdos132.AnchorFields

/-- The common first k exterior vertices, followed by the last vertex of each parent. -/
def extendPair (k : Nat) (a b : Fields) (lastHue : Nat) : Fields :=
  ⟨fun i => if i<k+1 then a.key i else b.key k,
   fun i j => if j<k+1 then a.hue i j else if i<k then b.hue i k else lastHue⟩

theorem extendPair_agrees {k : Nat} {a b g : Fields}
    (ha : Agrees (k+1) a (deleted g (k+1))) (hb : Agrees (k+1) b (deleted g k)) :
    Agrees (k+2) (extendPair k a b (g.hue k (k+1))) g := by
  constructor
  · intro i hi
    if h : i<k+1 then
      simpa only [extendPair,deleted,erase,if_pos h] using ha.1 i h
    else
      have ei : i=k+1 := by omega
      subst i
      simpa only [extendPair,deleted,erase,if_neg (Nat.lt_irrefl (k+1)),
        if_neg (Nat.lt_irrefl k)] using hb.1 k (by omega)
  · intro i j ij hj
    if h : j<k+1 then
      have h' : i<k+1 := by omega
      simpa only [extendPair,deleted,erase,if_pos h,if_pos h'] using ha.2 i j ij h
    else
      have ej : j=k+1 := by omega
      subst j
      if h' : i<k then
        simpa only [extendPair,deleted,erase,if_neg (Nat.lt_irrefl (k+1)),if_pos h',
          if_neg (Nat.lt_irrefl k)] using hb.2 i k h' (by omega)
      else
        have ei : i=k := by omega
        subst i
        simp only [extendPair,if_neg (Nat.lt_irrefl _)]

theorem prefix_of_parents {k : Nat} {a b g : Fields}
    (ha : Agrees (k+1) a (deleted g (k+1))) (hb : Agrees (k+1) b (deleted g k)) :
    Agrees k a b := by
  constructor
  · intro i h
    have h₁ := ha.1 i (by omega)
    have h₂ := hb.1 i (by omega)
    simp only [deleted,erase,if_pos h,if_pos (show i<k+1 by omega)] at h₁ h₂
    exact h₁.trans h₂.symm
  · intro i j ij hj
    have ilt : i<k := by omega
    have h₁ := ha.2 i j ij (by omega)
    have h₂ := hb.2 i j ij (by omega)
    simp only [deleted,erase,if_pos ilt,if_pos hj,if_pos (show i<k+1 by omega),
      if_pos (show j<k+1 by omega)] at h₁ h₂
    exact h₁.trans h₂.symm

def Contains (n : Nat) (bank : List Fields) (g : Fields) : Prop :=
  ∃ v ∈ bank, Agrees n v g

/-- The only colour left undetermined by the two prefix-sharing parents labels
their two last vertices. Testing all other deletions then certifies the extension. -/
def ClosedAt (k : Nat) (old new : List Fields) : Prop :=
  ∀ a ∈ old, ∀ b ∈ old, Agrees k a b → a.key k < b.key k →
    ∀ h, h<5 → (∀ i, i<k+2 → Contains (k+1) old (deleted (extendPair k a b h) i)) →
    Contains (k+2) new (extendPair k a b h)

theorem erase_agrees_at {k : Nat} {a b : Fields} (h : Agrees (k+2) a b) (d : Nat) :
    Agrees (k+1) (deleted a d) (deleted b d) := by
  have lim (i : Nat) (hi : i<k+1) : erase d i < k+2 := by unfold erase; split <;> omega
  exact ⟨fun i hi => h.1 _ (lim i hi),fun i j ij hj => h.2 _ _ (erase_strict d ij) (lim j hj)⟩

theorem hereditary_step {k : Nat} (old new : List Fields) (con : ClosedAt k old new) (g : Fields)
    (order : g.key k < g.key (k+1)) (hue : g.hue k (k+1) < 5)
    (faces : ∀ d, d<k+2 → Contains (k+1) old (deleted g d)) : Contains (k+2) new g := by
  obtain ⟨a,ha,da⟩ := faces (k+1) (by omega)
  obtain ⟨b,hb,db⟩ := faces k (by omega)
  have ka : a.key k = g.key k := by
    simpa only [deleted,erase,if_pos (show k<k+1 by omega)] using da.1 k (by omega)
  have kb : b.key k = g.key (k+1) := by
    simpa only [deleted,erase,if_neg (Nat.lt_irrefl _)] using db.1 k (by omega)
  have ranked : a.key k < b.key k := by rw [ka,kb]; exact order
  have matchAll := extendPair_agrees da db
  have every (d : Nat) (bound : d<k+2) :
      Contains (k+1) old (deleted (extendPair k a b (g.hue k (k+1))) d) := by
    obtain ⟨r,hr,fit⟩ := faces d bound
    exact ⟨r,hr,fit.trans (erase_agrees_at matchAll d).symm⟩
  obtain ⟨r,hr,fit⟩ := con a ha b hb (prefix_of_parents da db) ranked _ hue every
  exact ⟨r,hr,fit.trans matchAll⟩

end Erdos132.AnchorFields
#print axioms Erdos132.AnchorFields.extendPair_agrees
#print axioms Erdos132.AnchorFields.hereditary_step
