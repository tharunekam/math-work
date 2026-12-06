import W101Tables

/-! Affine families of square tilings by sixteen distinct oblongs.
The two wall patterns come from Erich Friedman's dissection 0602/10,26.gif.
At parameter t the square has side 78 + 26*t. -/

namespace W101.AffineOblongs

open OMA.S_mo_314229 W101Shelf
open scoped BigOperators

structure Row where
  label : ℕ
  growth : ℕ
  x : ℕ
  dx : ℕ
  y : ℕ
  dy : ℕ
  upright : Bool

private def aff (a d t : ℕ) := a + d*t

private def key {n : ℕ} (rows : Fin (n+1) → Row) (t : ℕ) (i : Fin (n+1)) :=
  aff (rows i).label (rows i).growth t

def inventory {n : ℕ} (rows : Fin (n+1) → Row) (t : ℕ) : Finset ℕ :=
  Finset.univ.image (key rows t)

private abbrev Before (x dx w dw bound dbound : ℕ) : Prop :=
  x+w ≤ bound ∧ dx+dw ≤ dbound

private theorem before_at {x dx w dw bound dbound : ℕ}
    (h : Before x dx w dw bound dbound) (t : ℕ) :
    aff x dx t + aff w dw t ≤ aff bound dbound t := by
  obtain ⟨base, slope⟩ := h
  have step := Nat.mul_le_mul_right t slope
  simp only [Nat.add_mul] at step
  unfold aff
  omega

private theorem width_at (a d t : ℕ) (r : Bool) :
    wd (aff a d t) r = aff (wd a r) d t := by
  cases r <;> simp [wd, aff] <;> omega

private theorem height_at (a d t : ℕ) (r : Bool) :
    ht (aff a d t) r = aff (ht a r) d t := by
  cases r <;> simp [ht, aff] <;> omega

private abbrev Ordered (a b : Row) : Prop :=
  a.label < b.label ∧ a.growth ≤ b.growth

private abbrev LeftOf (a b : Row) : Prop :=
  Before a.x a.dx (wd a.label a.upright) a.growth b.x b.dx

private abbrev Below (a b : Row) : Prop :=
  Before a.y a.dy (ht a.label a.upright) a.growth b.y b.dy

private abbrev Certificate {n : ℕ} (rows : Fin (n+1) → Row) (s ds : ℕ) : Prop :=
  (∀ i j, i ≠ j → Ordered (rows i) (rows j) ∨ Ordered (rows j) (rows i)) ∧
  (∀ i, Before (rows i).x (rows i).dx (wd (rows i).label (rows i).upright) (rows i).growth s ds ∧
        Before (rows i).y (rows i).dy (ht (rows i).label (rows i).upright) (rows i).growth s ds) ∧
  (∀ i j, i ≠ j → LeftOf (rows i) (rows j) ∨ LeftOf (rows j) (rows i) ∨
      Below (rows i) (rows j) ∨ Below (rows j) (rows i)) ∧
  (∑ i, (rows i).label * ((rows i).label+1)) = s*s ∧
  (∑ i, (rows i).growth * (2*(rows i).label+1)) = 2*s*ds ∧
  (∑ i, (rows i).growth * (rows i).growth) = ds*ds

private theorem key_injective {n s ds : ℕ} {rows : Fin (n+1) → Row}
    (cert : Certificate rows s ds) (t : ℕ) : Function.Injective (key rows t) := by
  intro i j same
  by_contra ne
  unfold key aff at same
  rcases cert.1 i j ne with ⟨base,slope⟩ | ⟨base,slope⟩ <;>
    have step := Nat.mul_le_mul_right t slope <;> omega

private noncomputable def packing {n s ds : ℕ} {rows : Fin (n+1) → Row}
    (cert : Certificate rows s ds) (t : ℕ) :
    Packing (inventory rows t) (aff s ds t) (aff s ds t) := by
  classical
  have inj := key_injective cert t
  obtain ⟨_, fits, apart, area0, area1, area2⟩ := cert
  let inv : ℕ → Fin (n+1) := Function.invFun (key rows t)
  have left (i : Fin (n+1)) : inv (key rows t i) = i := Function.leftInverse_invFun inj i
  refine ⟨fun k => aff (rows (inv k)).x (rows (inv k)).dx t,
    fun k => aff (rows (inv k)).y (rows (inv k)).dy t,
    fun k => (rows (inv k)).upright, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    simp only [left]
    simp only [key, width_at, height_at]
    exact ⟨before_at (fits i).1 t, before_at (fits i).2 t⟩
  · intro k hk l hl ne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
    have hij : i ≠ j := fun e => ne (congrArg (key rows t) e)
    simp only [left]
    simp only [key, width_at, height_at]
    rcases apart i j hij with h | h | h | h
    · exact Or.inl (before_at h t)
    · exact Or.inr (Or.inl (before_at h t))
    · exact Or.inr (Or.inr (Or.inl (before_at h t)))
    · exact Or.inr (Or.inr (Or.inr (before_at h t)))
  · unfold inventory
    rw [Finset.sum_image (fun a _ b _ eq => inj eq)]
    calc
      _ = ∑ i, ((rows i).label * ((rows i).label+1) +
          ((rows i).growth * (2*(rows i).label+1)) * t +
          ((rows i).growth * (rows i).growth) * (t*t)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [key, aff]
        ring
      _ = (∑ i, (rows i).label * ((rows i).label+1)) +
          (∑ i, (rows i).growth * (2*(rows i).label+1)) * t +
          (∑ i, (rows i).growth * (rows i).growth) * (t*t) := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by rw [area0, area1, area2]; unfold aff; ring

private theorem tiles_of_cert {n s ds : ℕ} {rows : Fin (n+1) → Row}
    (cert : Certificate rows s ds) (positive : 0 < s) (t : ℕ) : Tiles (inventory rows t) := by
  let p := packing cert t
  exact Oblongs314229.tiles_of_packing (s := aff s ds t) (by unfold aff; omega)
    (inventory rows t) _ _ _ p.bounds p.sep p.area

def first : Fin 16 → Row := ![
  ⟨29, 10, 0, 0, 49, 16, false⟩,
  ⟨30, 10, 0, 0, 18, 6, true⟩,
  ⟨26, 9, 51, 17, 0, 0, false⟩,
  ⟨27, 9, 51, 17, 26, 9, true⟩,
  ⟨24, 8, 53, 18, 54, 18, false⟩,
  ⟨23, 8, 30, 10, 54, 18, true⟩,
  ⟨21, 7, 30, 10, 32, 11, true⟩,
  ⟨18, 6, 0, 0, 0, 0, false⟩,
  ⟨17, 6, 19, 6, 0, 0, true⟩,
  ⟨14, 5, 36, 12, 0, 0, false⟩,
  ⟨11, 4, 30, 10, 21, 7, false⟩,
  ⟨8, 3, 42, 14, 14, 5, false⟩,
  ⟨9, 3, 42, 14, 22, 8, true⟩,
  ⟨6, 2, 36, 12, 14, 5, true⟩,
  ⟨3, 1, 32, 11, 18, 6, false⟩,
  ⟨2, 1, 30, 10, 18, 6, true⟩
]

private theorem first_certificate : Certificate first 78 26 := by decide +kernel

theorem first_tiles (t : ℕ) : Tiles (inventory first t) :=
  tiles_of_cert first_certificate (by decide) t

theorem first_card (t : ℕ) : (inventory first t).card = 16 := by
  unfold inventory
  rw [Finset.card_image_of_injective _ (key_injective first_certificate t)]
  simp

def second : Fin 16 → Row := ![
  ⟨29, 10, 0, 0, 49, 16, false⟩,
  ⟨30, 10, 0, 0, 18, 6, true⟩,
  ⟨26, 9, 51, 17, 0, 0, false⟩,
  ⟨27, 9, 51, 17, 26, 9, true⟩,
  ⟨24, 8, 53, 18, 54, 18, false⟩,
  ⟨23, 8, 30, 10, 54, 18, true⟩,
  ⟨20, 7, 30, 10, 34, 11, false⟩,
  ⟨18, 6, 0, 0, 0, 0, false⟩,
  ⟨17, 6, 19, 6, 0, 0, true⟩,
  ⟨15, 5, 36, 12, 0, 0, true⟩,
  ⟨12, 4, 30, 10, 21, 7, true⟩,
  ⟨8, 3, 42, 14, 16, 5, false⟩,
  ⟨9, 3, 42, 14, 24, 8, true⟩,
  ⟨5, 2, 36, 12, 16, 5, false⟩,
  ⟨3, 1, 32, 11, 18, 6, false⟩,
  ⟨2, 1, 30, 10, 18, 6, true⟩
]

private theorem second_certificate : Certificate second 78 26 := by decide +kernel

theorem second_tiles (t : ℕ) : Tiles (inventory second t) :=
  tiles_of_cert second_certificate (by decide) t

theorem second_card (t : ℕ) : (inventory second t).card = 16 := by
  unfold inventory
  rw [Finset.card_image_of_injective _ (key_injective second_certificate t)]
  simp


end W101.AffineOblongs

#print axioms W101.AffineOblongs.first_tiles
#print axioms W101.AffineOblongs.first_card
#print axioms W101.AffineOblongs.second_tiles
#print axioms W101.AffineOblongs.second_card
