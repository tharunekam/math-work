import HookModel

/-!
# Integer coordinates for bounded hook–content sliding

Christian Krattenthaler's Algorithms HC and HC* use entries between
`1 + row - column` and the alphabet bound for a content tabloid and entries
between the negative arm and the leg for a hook tabloid. The functions below
translate these intervals pointwise to the registered natural-number objects.
Source: C. Krattenthaler, J. Combin. Theory Ser. A 88 (1999), 66–92,
Sections 2–3, https://arxiv.org/abs/math/9807068.
-/

namespace TableauFleet

open OMA.S_mo_270482

def hcArm (s : Finset Cell) (c : Cell) : ℕ :=
  (s.filter fun u => u.1 = c.1 ∧ c.2 < u.2).card

def hcLeg (s : Finset Cell) (c : Cell) : ℕ :=
  (s.filter fun u => u.2 = c.2 ∧ c.1 < u.1).card

abbrev HCInterval (lo hi : ℤ) := {z : ℤ // lo ≤ z ∧ z ≤ hi}

/-- Translation by the left endpoint, including the empty interval case. -/
def hcIntervalEquiv (n : ℕ) (lo hi : ℤ) (hn : (n : ℤ) = hi - lo + 1) :
    Fin n ≃ HCInterval lo hi where
  toFun u := ⟨lo + u.val, by have := u.isLt; constructor <;> omega⟩
  invFun z := ⟨(z.val - lo).toNat, by obtain ⟨hl, hu⟩ := z.property; omega⟩
  left_inv u := by apply Fin.ext; dsimp; omega
  right_inv z := by
    apply Subtype.ext
    dsimp
    obtain ⟨hl, hu⟩ := z.property
    omega

abbrev HCSignedHook (s : Finset Cell) :=
  (c : ↥s) → HCInterval (-(hcArm s c.val : ℤ)) (hcLeg s c.val : ℤ)

abbrev HCSignedContent (k : ℕ) (s : Finset Cell) :=
  (c : ↥s) → HCInterval (1 + (c.val.1 : ℤ) - (c.val.2 : ℤ)) (k : ℤ)

def hookToSigned (s : Finset Cell) : HookTabloid s ≃ HCSignedHook s :=
  Equiv.piCongrRight fun c =>
    hcIntervalEquiv _ _ _ (by
      change ((1 + hcArm s c.val + hcLeg s c.val : ℕ) : ℤ) = _
      omega)

def contentToSigned (k : ℕ) (s : Finset Cell) (hr : ∀ c ∈ s, c.1 < k) :
    ContentTabloid k s ≃ HCSignedContent k s :=
  Equiv.piCongrRight fun c =>
    hcIntervalEquiv _ _ _ (by
      have := hr c.val c.property
      change ((k + c.val.2 - c.val.1 : ℕ) : ℤ) = _
      omega)

/-- Integer entries as in Algorithm HC. The default off the diagram is one,
which is the image of Mathlib's off-diagram default zero. -/
structure HCTableau (shape : YoungDiagram) (k : ℕ) where
  entry : ℕ → ℕ → ℤ
  positive : ∀ i j, 1 ≤ entry i j
  bounded : ∀ i j, (i, j) ∈ shape → entry i j ≤ k
  rows : ∀ {i j₁ j₂}, j₁ < j₂ → (i, j₂) ∈ shape → entry i j₁ ≤ entry i j₂
  cols : ∀ {i₁ i₂ j}, i₁ < i₂ → (i₂, j) ∈ shape → entry i₁ j < entry i₂ j
  outside : ∀ i j, (i, j) ∉ shape → entry i j = 1

theorem HCTableau.ext {shape : YoungDiagram} {k : ℕ} {T U : HCTableau shape k}
    (entries : T.entry = U.entry) : T = U := by
  cases T
  cases U
  cases entries
  rfl

def toHCTableau {shape : YoungDiagram} {k : ℕ}
    (T : BoundedTableau shape k) : HCTableau shape k where
  entry i j := (T.val i j : ℤ) + 1
  positive i j := by omega
  bounded i j h := by
    have hu := T.property (i, j) h
    change T.val i j < k at hu
    omega
  rows {i j₁ j₂} h hc := by have := T.val.row_weak h hc; omega
  cols {i₁ i₂ j} h hc := by have := T.val.col_strict h hc; omega
  outside i j h := by simp [T.val.zeros h]

def ofHCTableau {shape : YoungDiagram} {k : ℕ}
    (T : HCTableau shape k) : BoundedTableau shape k :=
  ⟨{ entry := fun i j => (T.entry i j - 1).toNat
     row_weak' := by
       intro i j₁ j₂ h hc
       have := T.rows h hc
       omega
     col_strict' := by
       intro i₁ i₂ j h hc
       have := T.cols h hc
       have := T.positive i₁ j
       omega
     zeros' := by
       intro i j h
       simp [T.outside i j h] }, by
    rintro ⟨i,j⟩ h
    change (T.entry i j - 1).toNat < k
    have := T.positive i j
    have := T.bounded i j h
    omega⟩

def boundedTableauToSigned (shape : YoungDiagram) (k : ℕ) :
    BoundedTableau shape k ≃ HCTableau shape k where
  toFun := toHCTableau
  invFun := ofHCTableau
  left_inv T := by
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    change ((T.val i j : ℤ) + 1 - 1).toNat = T.val i j
    simp
  right_inv T := by
    apply HCTableau.ext
    funext i j
    change (((T.entry i j - 1).toNat : ℕ) : ℤ) + 1 = T.entry i j
    have := T.positive i j
    omega

/-- Pass from a signed hook–content bijection to the exact registered factors. -/
def hcCoordinates {shape : YoungDiagram} {k : ℕ}
    (hr : ∀ c ∈ shape.cells, c.1 < k)
    (e : HCSignedContent k shape.cells ≃ HCTableau shape k × HCSignedHook shape.cells) :
    BoundedTableau shape k × HookTabloid shape.cells ≃ ContentTabloid k shape.cells :=
  ((boundedTableauToSigned shape k).prodCongr (hookToSigned shape.cells)).trans
    (e.symm.trans (contentToSigned k shape.cells hr).symm)

end TableauFleet
