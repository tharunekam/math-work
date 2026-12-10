import TwinsNormalize

/-! # Relabel both trees while fixing all unused labels -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

abbrev P6 := Equiv.Perm (Fin 6)
abbrev P12 := Equiv.Perm (Fin 12)

def evenSlot (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩

theorem up_slot : ∀ i, up (evenSlot i) = i := by decide

def rootOrder (p : P6) (i : Fin 3) : Fin 3 := up (p (evenSlot i))

abbrev Respects (p : P6) := ∀ i j : Fin 6,
  i.val / 2 = j.val / 2 ↔ (p i).val / 2 = (p j).val / 2

theorem rootOrder_up {p : P6} (hp : Respects p) (j : Fin 6) :
    rootOrder p (up j) = up (p j) := by
  apply Fin.ext
  apply (hp (evenSlot (up j)) j).mp
  exact congrArg Fin.val (up_slot (up j))

theorem sibling_iff (p : P6)
    (hp : ∀ i j : Fin 6, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2) :
    Respects p := by
  have lift (j : Fin 6) : rootOrder p (up j) = up (p j) :=
    Fin.ext (hp (evenSlot (up j)) j (congrArg Fin.val (up_slot (up j))))
  have sur : Function.Surjective (rootOrder p) := by
    intro i
    refine ⟨up (p.symm (evenSlot i)), ?_⟩
    rw [lift, p.apply_symm_apply, up_slot]
  have inj := (Finite.surjective_iff_bijective.mp sur).1
  intro i j
  refine ⟨hp i j, ?_⟩
  intro eq
  have e : up (p i) = up (p j) := Fin.ext eq
  rw [← lift, ← lift] at e
  exact congrArg Fin.val (inj e)

theorem rootOrder_inj {p : P6} (hp : Respects p) : Function.Injective (rootOrder p) := by
  intro i j eq
  have uv : up (evenSlot i) = up (evenSlot j) :=
    Fin.ext ((hp _ _).mpr (congrArg Fin.val eq))
  rwa [up_slot, up_slot] at uv

theorem rootOrder_fix {p : P6} (hp : p 0 = 0) : rootOrder p 0 = 0 := by
  change up (p 0) = 0
  rw [hp]
  rfl

def move (a : Fin 3 → Fin 3) (p : P6) (q : P12) : Code → Code
  | .inl _ => .inl ()
  | .inr (.inl i) => .inr (.inl (a i))
  | .inr (.inr (.inl j)) => .inr (.inr (.inl (p j)))
  | .inr (.inr (.inr k)) => .inr (.inr (.inr (q k)))

theorem move_same {short : Bool} {a : Fin 3 → Fin 3} {p : P6} {q : P12}
    (ha : Function.Injective a) (hp : short = true → p 0 = 0)
    (hq : short = true → q 0 = 0) (x y : Code) :
    same short (move a p q x) (move a p q y) = same short x y := by
  have ov (j : Fin 6) (k : Fin 12) :
      (short = true ∧ p j = 0 ∧ q k = 0) ↔ (short = true ∧ j = 0 ∧ k = 0) := by
    constructor
    · rintro ⟨hs,x,y⟩
      exact ⟨hs,p.injective (x.trans (hp hs).symm),q.injective (y.trans (hq hs).symm)⟩
    · rintro ⟨hs,rfl,rfl⟩
      exact ⟨hs,hp hs,hq hs⟩
  rcases x with _ | i | j | k <;> rcases y with _ | r | s | w <;>
    simp [move, same, ha.eq_iff, ov]

def Spare (short : Bool) (x : V) := 22 ≤ x.val ∨ short = true ∧ x = 10

theorem used_label : ∀ short i, ¬ Spare short (label short i) := by
  unfold Spare
  decide +kernel

theorem extend_fixed {short : Bool} (m : Code → Code)
    (hm : ∀ i j, same short (m i) (m j) = same short i j) :
    ∃ r : Equiv.Perm V, (∀ i, r (label short i) = label short (m i)) ∧
      ∀ x, Spare short x → r x = x := by
  classical
  let U := {x : V // Spare short x}
  let f : Code ⊕ U → V := Sum.elim (label short) Subtype.val
  let g : Code ⊕ U → V := Sum.elim (fun i => label short (m i)) Subtype.val
  have dis (i : Code) (x : U) : label short i ≠ x.val := by
    intro eq
    exact used_label short i (eq.symm ▸ x.property)
  have eq : ∀ i j, f i = f j ↔ g i = g j := by
    rintro (i | x) (j | y)
    · change label short i = label short j ↔ label short (m i) = label short (m j)
      rw [labels_agree, labels_agree, hm]
    · exact iff_of_false (dis i y) (dis (m i) y)
    · exact iff_of_false (dis j x).symm (dis (m j) x).symm
    · exact Iff.rfl
  obtain ⟨r,hr⟩ := extend_labels f g eq
  exact ⟨r,fun i => hr (.inl i),fun x hx => hr (.inr ⟨x,hx⟩)⟩

theorem reorder_trees {short : Bool} {R : Inc} (t : Trees short R)
    (p : Bool → Equiv.Perm (Fin 6)) (q : Bool → Equiv.Perm (Fin 12))
    (hp : ∀ s (i j : Fin 6), i.val / 2 = j.val / 2 ↔ (p s i).val / 2 = (p s j).val / 2)
    (hp0 : short = true → ∀ s, p s 0 = 0)
    (hq : ∀ s (i : Fin 12), (q s i).val / 2 = (p s ⟨i.val / 2, by omega⟩).val)
    (hq0 : short = true → ∀ s, q s 0 = 0) :
    ∃ r : Perms, Trees short (renamed R r) ∧
      (∀ s i, r (!s) (leaf short i) = leaf short (q s i)) ∧
      (∀ s x, (22 ≤ x.val ∨ short = true ∧ x = 10) → r s x = x) := by
  have all (s : Bool) := extend_fixed (short := short)
    (move (rootOrder (p (!s))) (p s) (q (!s)))
    (move_same (rootOrder_inj (hp (!s))) (fun e => hp0 e s) (fun e => hq0 e (!s)))
  choose r maps fixed using all
  have zero (s : Bool) : r s 0 = 0 := maps s (.inl ())
  have one (s : Bool) (i : Fin 3) :
      r (!s) (Fin.ofNat 35 (1+i.val)) = Fin.ofNat 35 (1+(rootOrder (p s) i).val) := by
    have e := maps (!s) (.inr (.inl i))
    rw [Bool.not_not] at e
    exact e
  have two (s : Bool) (j : Fin 6) :
      r s (Fin.ofNat 35 (4+j.val)) = Fin.ofNat 35 (4+(p s j).val) :=
    maps s (.inr (.inr (.inl j)))
  have three (s : Bool) (i : Fin 12) :
      r (!s) (leaf short i) = leaf short (q s i) := by
    have e := maps (!s) (.inr (.inr (.inr i)))
    rw [Bool.not_not] at e
    exact e
  refine ⟨r,?_,three,fixed⟩
  constructor
  · intro s i
    rw [renamed_side]
    change side R s (r s 0) (r (!s) (Fin.ofNat 35 (1+i.val))) = true
    rw [zero, one]
    exact t.one _ _
  · intro s j
    rw [renamed_side, Bool.not_not]
    change side R (!s) (r (!s) (Fin.ofNat 35 (1+(up j).val)))
      (r s (Fin.ofNat 35 (4+j.val))) = true
    rw [one, two, rootOrder_up (hp s)]
    exact t.two s (p s j)
  · intro s k
    rw [renamed_side]
    change side R s (r s (Fin.ofNat 35 (4+(down k).val))) (r (!s) (leaf short k)) = true
    have eq : p s (down k) = down (q s k) := Fin.ext (hq s k).symm
    rw [two, three, eq]
    exact t.three s (q s k)
  · intro s i hi
    rw [renamed_distant, zero]
    have e := one (!s) i
    rw [Bool.not_not] at e
    rw [e]
    apply t.remote
    rcases hi with long | ni
    · exact Or.inl long
    · cases hs : short
      · exact Or.inl rfl
      · right
        intro bad
        exact ni (rootOrder_inj (hp (!s)) (bad.trans (rootOrder_fix (hp0 hs (!s))).symm))

end Cage70.Twins

#print axioms Cage70.Twins.extend_fixed
#print axioms Cage70.Twins.reorder_trees
