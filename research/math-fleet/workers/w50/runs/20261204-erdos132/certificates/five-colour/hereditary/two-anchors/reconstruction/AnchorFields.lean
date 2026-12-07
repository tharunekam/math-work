module
prelude
public import Init.Data.List.Lemmas
public import Init.Data.List.Nat.Range
public import Init.Data.Nat.Bitwise.Lemmas
@[expose] public section

namespace Erdos132.AnchorFields

/-- Five or six labelled outside vertices. Entries beyond the stated size carry no meaning. -/
structure Fields where
  key : Nat → Nat
  hue : Nat → Nat → Nat

def Agrees (n : Nat) (a b : Fields) : Prop :=
  (∀ i, i<n → a.key i = b.key i) ∧
  (∀ i j, i<j → j<n → a.hue i j = b.hue i j)

def erase (d i : Nat) : Nat := if i<d then i else i+1

def deleted (a : Fields) (d : Nat) : Fields :=
  ⟨fun i => a.key (erase d i), fun i j => a.hue (erase d i) (erase d j)⟩

theorem fold_entries {A B : Type} (l : List A) (f g : B → A → B)
    (agree : ∀ a ∈ l, ∀ b, f b a = g b a) (start : B) :
    l.foldl f start = l.foldl g start := by
  induction l generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [agree x (List.mem_cons_self ..)]
    exact ih (fun a ha b => agree a (List.mem_cons_of_mem _ ha) b) _

/-- The same field encoder represents full cards and compressed four-site prefixes.
The first outside edge starts at the supplied bit offset. -/
def packed (n edgeStart : Nat) (a : Fields) : Nat :=
  (List.range n).foldl (fun s j => s + (a.key j <<< (10*j)) +
    (List.range j).foldl (fun t i => t + (a.hue i j <<< (edgeStart + 3*(j*(j-1)/2+i)))) 0) 0

theorem pack_agrees {a b : Fields} {n : Nat} (hs : Agrees n a b) (k : Nat) :
    packed n k a = packed n k b := by
  unfold packed
  apply fold_entries
  intro j hj val
  have jn := List.mem_range.mp hj
  rw [hs.1 j jn]
  have sub : (List.range j).foldl (fun t i => t + (a.hue i j <<< (k+3*(j*(j-1)/2+i)))) 0 =
      (List.range j).foldl (fun t i => t + (b.hue i j <<< (k+3*(j*(j-1)/2+i)))) 0 := by
    apply fold_entries
    intro i hi total
    rw [hs.2 i j (List.mem_range.mp hi) jn]
  rw [sub]

theorem erase_lt {d i : Nat} (hi : i<5) : erase d i < 6 := by
  unfold erase
  split <;> omega

theorem erase_strict (d : Nat) {i j : Nat} (lt : i<j) : erase d i < erase d j := by
  unfold erase
  split <;> split <;> omega

theorem erase_agrees {a b : Fields} (h : Agrees 6 a b) (d : Nat) :
    Agrees 5 (deleted a d) (deleted b d) :=
  ⟨fun i hi => h.1 _ (erase_lt hi),
   fun i j lt hj => h.2 _ _ (erase_strict d lt) (erase_lt hj)⟩

theorem first_four_of_two_faces {a b g : Fields}
    (ha : Agrees 5 a (deleted g 5)) (hb : Agrees 5 b (deleted g 4)) : Agrees 4 a b := by
  constructor
  · intro i hi
    have h₁ := ha.1 i (by omega)
    have h₂ := hb.1 i (by omega)
    simp only [deleted,erase,if_pos hi,if_pos (show i<5 by omega)] at h₁ h₂
    exact h₁.trans h₂.symm
  · intro i j hij hj
    have i4 : i<4 := by omega
    have h₁ := ha.2 i j hij (by omega)
    have h₂ := hb.2 i j hij (by omega)
    simp only [deleted,erase,if_pos hj,if_pos i4,if_pos (show j<5 by omega),
      if_pos (show i<5 by omega)] at h₁ h₂
    exact h₁.trans h₂.symm

def joined (a b : Fields) (h : Nat) : Fields :=
  ⟨fun i => if i<5 then a.key i else b.key 4,
   fun i j => if j<5 then a.hue i j else if i<4 then b.hue i 4 else h⟩

theorem joined_agrees {a b g : Fields}
    (ha : Agrees 5 a (deleted g 5)) (hb : Agrees 5 b (deleted g 4)) :
    Agrees 6 (joined a b (g.hue 4 5)) g := by
  constructor
  · intro i hi
    if h : i<5 then
      simpa only [joined,deleted,erase,if_pos h] using ha.1 i h
    else
      have e : i=5 := by omega
      subst i
      simpa only [joined,deleted,erase,if_neg (by decide : ¬5<5),
        if_neg (by decide : ¬4<4)] using hb.1 4 (by decide)
  · intro i j ij hj
    if j5 : j<5 then
      have i5 : i<5 := by omega
      simpa only [joined,deleted,erase,if_pos j5,if_pos i5] using ha.2 i j ij j5
    else
      have ej : j=5 := by omega
      subst j
      if i4 : i<4 then
        simpa only [joined,deleted,erase,if_neg (by decide : ¬5<5),if_pos i4,
          if_neg (by decide : ¬4<4)] using hb.2 i 4 i4 (by decide)
      else
        have ei : i=4 := by omega
        subst i
        rfl

theorem Agrees.symm {n : Nat} {a b : Fields} (h : Agrees n a b) : Agrees n b a :=
  ⟨fun i hi => (h.1 i hi).symm,fun i j ij hj => (h.2 i j ij hj).symm⟩

theorem Agrees.trans {n : Nat} {a b c : Fields} (h : Agrees n a b) (k : Agrees n b c) :
    Agrees n a c := ⟨fun i hi => (h.1 i hi).trans (k.1 i hi),
      fun i j ij hj => (h.2 i j ij hj).trans (k.2 i j ij hj)⟩

end Erdos132.AnchorFields
#print axioms Erdos132.AnchorFields.pack_agrees
#print axioms Erdos132.AnchorFields.joined_agrees
