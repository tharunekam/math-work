import OMAStatements.S_mo_314229

/-! Integer dilations of the 104-square domino layout in
`positive-square-208.json`. Each scaled block is cut into two genuine
consecutive-sided oblongs. The exact-coverage argument uses the finite
footprint method from the registered proof of mo-314229.R1.H1. -/

namespace W101.ScaledDomino104
open OMA.S_mo_314229

def scales : Finset ℕ := {3, 4, 5, 16, 20, 21, 22, 24, 26, 28, 29, 30}

private def encode (r : ℕ) (p : ℕ × Bool) : ℕ :=
  if p.2 then r * p.1 else r * p.1 - 1

/-- Both oblongs from each block of short side `r*j`. -/
def inventory (r : ℕ) : Finset ℕ :=
  (scales ×ˢ (Finset.univ : Finset Bool)).image (encode r)

/-- The containing square has the specified side. -/
def CoversSquare (A : Finset ℕ) (s : ℕ) : Prop :=
  ∃ (x y : ℕ → ℕ) (rot : ℕ → Bool),
    (∀ k ∈ A, x k + wd k (rot k) ≤ s ∧ y k + ht k (rot k) ≤ s) ∧
    (∀ i < s, ∀ j < s, ∃! k, k ∈ A ∧ x k ≤ i ∧ i < x k + wd k (rot k) ∧
      y k ≤ j ∧ j < y k + ht k (rot k))

private structure Slot where
  j : ℕ
  x : ℕ
  y : ℕ
  horizontal : Bool
  second : Bool

private def slot (i : Fin 24) : Slot :=
  match i.val with
  | 0 => ⟨3, 29, 82, false, false⟩
  | 1 => ⟨3, 29, 82, false, true⟩
  | 2 => ⟨4, 76, 40, false, false⟩
  | 3 => ⟨4, 76, 40, false, true⟩
  | 4 => ⟨5, 55, 30, false, false⟩
  | 5 => ⟨5, 55, 30, false, true⟩
  | 6 => ⟨16, 0, 88, true, false⟩
  | 7 => ⟨16, 0, 88, true, true⟩
  | 8 => ⟨20, 60, 0, false, false⟩
  | 9 => ⟨20, 60, 0, false, true⟩
  | 10 => ⟨21, 55, 40, false, false⟩
  | 11 => ⟨21, 55, 40, false, true⟩
  | 12 => ⟨22, 32, 82, true, false⟩
  | 13 => ⟨22, 32, 82, true, true⟩
  | 14 => ⟨24, 80, 0, false, false⟩
  | 15 => ⟨24, 80, 0, false, true⟩
  | 16 => ⟨26, 29, 30, false, false⟩
  | 17 => ⟨26, 29, 30, false, true⟩
  | 18 => ⟨28, 76, 48, false, false⟩
  | 19 => ⟨28, 76, 48, false, true⟩
  | 20 => ⟨29, 0, 30, false, false⟩
  | 21 => ⟨29, 0, 30, false, true⟩
  | 22 => ⟨30, 0, 0, true, false⟩
  | _ => ⟨30, 0, 0, true, true⟩

private def tag (i : Fin 24) : ℕ × Bool := ((slot i).j, (slot i).second)

private lemma tags :
    Finset.univ.image tag = scales ×ˢ (Finset.univ : Finset Bool) := by decide +kernel

private lemma positive_scale : ∀ i : Fin 24, 0 < (slot i).j := by decide +kernel

/-- An integer length as a function of the additional scale t = r - 2. -/
private structure Line where
  base : ℕ
  slope : ℕ
deriving DecidableEq

private def Line.eval (a : Line) (t : ℕ) := a.base + t * a.slope
private def Line.plus (a b : Line) : Line := ⟨a.base + b.base, a.slope + b.slope⟩
private def Line.up (a : Line) : Line := ⟨a.base + 1, a.slope⟩
private abbrev Below (a b : Line) := a.base ≤ b.base ∧ a.slope ≤ b.slope
private abbrev StrictlyBelow (a b : Line) := a.base < b.base ∧ a.slope ≤ b.slope

private lemma eval_plus (a b : Line) (t : ℕ) :
    (a.plus b).eval t = a.eval t + b.eval t := by
  simp only [Line.plus, Line.eval, Nat.mul_add]
  omega

private lemma eval_up (a : Line) (t : ℕ) : a.up.eval t = a.eval t + 1 := by
  simp only [Line.up, Line.eval]
  omega

private lemma eval_le {a b : Line} (h : Below a b) (t : ℕ) : a.eval t ≤ b.eval t :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_left t h.2)

private lemma eval_lt {a b : Line} (h : StrictlyBelow a b) (t : ℕ) : a.eval t < b.eval t := by
  have hmul := Nat.mul_le_mul_left t h.2
  have hbase := h.1
  unfold Line.eval
  omega

private def short (b : Slot) : Line := ⟨2 * b.j, b.j⟩
private def shorter (b : Slot) : Line := ⟨2 * b.j - 1, b.j⟩
private def lengthKey (i : Fin 24) : Line :=
  if (slot i).second then short (slot i) else shorter (slot i)

private def originX (i : Fin 24) : Line :=
  let b := slot i
  let left : Line := ⟨2 * b.x, b.x⟩
  if b.horizontal && b.second then left.plus (shorter b) else left

private def originY (i : Fin 24) : Line :=
  let b := slot i
  let bottom : Line := ⟨2 * b.y, b.y⟩
  if !b.horizontal && b.second then bottom.plus (shorter b) else bottom

private def rotation (i : Fin 24) : Bool := (slot i).horizontal != (slot i).second
private def width (i : Fin 24) : Line := if rotation i then lengthKey i else (lengthKey i).up
private def height (i : Fin 24) : Line := if rotation i then (lengthKey i).up else lengthKey i
private def right (i : Fin 24) : Line := (originX i).plus (width i)
private def top (i : Fin 24) : Line := (originY i).plus (height i)
private def side : Line := ⟨208, 104⟩

private lemma side_eval (t : ℕ) : side.eval t = 104 * (t + 2) := by
  unfold side Line.eval
  ring

private def key (t : ℕ) (i : Fin 24) : ℕ := (lengthKey i).eval t

private lemma key_eq (t : ℕ) (i : Fin 24) : key t i = encode (t + 2) (tag i) := by
  have hj := positive_scale i
  cases h : (slot i).second <;>
    simp [key, lengthKey, tag, encode, short, shorter, h, Line.eval, Nat.add_mul] <;> omega

private lemma bounds_check : ∀ i : Fin 24, Below (right i) side ∧ Below (top i) side :=
  by decide +kernel

private lemma sep_check : ∀ i j : Fin 24, i ≠ j →
    Below (right i) (originX j) ∨ Below (right j) (originX i) ∨
    Below (top i) (originY j) ∨ Below (top j) (originY i) := by decide +kernel

private lemma key_order : ∀ i j : Fin 24, i ≠ j →
    StrictlyBelow (lengthKey i) (lengthKey j) ∨ StrictlyBelow (lengthKey j) (lengthKey i) :=
  by decide +kernel

private lemma key_injective (t : ℕ) : Function.Injective (key t) := by
  intro i j heq
  by_contra hne
  rcases key_order i j hne with h | h
  · exact (Nat.ne_of_lt (eval_lt h t)) heq
  · exact (Nat.ne_of_lt (eval_lt h t)) heq.symm

private lemma right_eval (t : ℕ) (i : Fin 24) :
    (right i).eval t = (originX i).eval t + wd (key t i) (rotation i) := by
  cases h : rotation i <;> simp [right, width, wd, h, key, eval_plus, eval_up]

private lemma top_eval (t : ℕ) (i : Fin 24) :
    (top i).eval t = (originY i).eval t + ht (key t i) (rotation i) := by
  cases h : rotation i <;> simp [top, height, ht, h, key, eval_plus, eval_up]

private def labels (t : ℕ) := Finset.univ.image (key t)

private lemma labels_eq (t : ℕ) : labels t = inventory (t + 2) := by
  have hp : key t = (encode (t + 2)) ∘ tag := funext (key_eq t)
  unfold labels inventory
  rw [hp, ← tags, Finset.image_image]

private lemma coefficients :
    (∑ i : Fin 24, (lengthKey i).base * ((lengthKey i).base + 1)) = 43264 ∧
    (∑ i : Fin 24, (lengthKey i).slope * (2 * (lengthKey i).base + 1)) = 43264 ∧
    (∑ i : Fin 24, (lengthKey i).slope * (lengthKey i).slope) = 10816 := by decide +kernel

private lemma area (t : ℕ) :
    (∑ k ∈ labels t, k * (k + 1)) = (104 * (t + 2)) * (104 * (t + 2)) := by
  have individual (i : Fin 24) : key t i * (key t i + 1) =
      (lengthKey i).base * ((lengthKey i).base + 1) +
      ((lengthKey i).slope * (2 * (lengthKey i).base + 1)) * t +
      ((lengthKey i).slope * (lengthKey i).slope) * (t*t) := by
    unfold key Line.eval
    ring
  unfold labels
  rw [Finset.sum_image ((key_injective t).injOn)]
  simp_rw [individual]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    coefficients.1, coefficients.2.1, coefficients.2.2]
  ring

private noncomputable def pick (t : ℕ) : ℕ → Fin 24 := Function.invFun (key t)

private lemma pick_key (t : ℕ) (i : Fin 24) : pick t (key t i) = i :=
  Function.leftInverse_invFun (key_injective t) i

private noncomputable def X (t k : ℕ) := (originX (pick t k)).eval t
private noncomputable def Y (t k : ℕ) := (originY (pick t k)).eval t
private noncomputable def Rot (t k : ℕ) := rotation (pick t k)

private lemma bounds (t k : ℕ) (hk : k ∈ labels t) :
    X t k + wd k (Rot t k) ≤ 104 * (t + 2) ∧ Y t k + ht k (Rot t k) ≤ 104 * (t + 2) := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  simpa only [X, Y, Rot, pick_key, right_eval, top_eval, side_eval] using
    And.intro (eval_le (bounds_check i).1 t) (eval_le (bounds_check i).2 t)

private lemma separated (t k : ℕ) (hk : k ∈ labels t) (l : ℕ) (hl : l ∈ labels t) (hne : k ≠ l) :
    X t k + wd k (Rot t k) ≤ X t l ∨ X t l + wd l (Rot t l) ≤ X t k ∨
    Y t k + ht k (Rot t k) ≤ Y t l ∨ Y t l + ht l (Rot t l) ≤ Y t k := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hl
  have hij : i ≠ j := fun e => hne (congrArg _ e)
  rcases sep_check i j hij with h | h | h | h
  · exact Or.inl (by simpa only [X, Rot, pick_key, right_eval] using eval_le h t)
  · exact Or.inr (Or.inl (by simpa only [X, Rot, pick_key, right_eval] using eval_le h t))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [Y, Rot, pick_key, top_eval] using eval_le h t)))
  · exact Or.inr (Or.inr (Or.inr (by simpa only [Y, Rot, pick_key, top_eval] using eval_le h t)))

/-- Full area and separation give exact coverage, proved for an abstract
inventory to prevent elaboration from unfolding the concrete 24-slot image. -/
set_option maxHeartbeats 2000000 in
private theorem exact_cover (A : Finset ℕ) (s : ℕ) (x y : ℕ → ℕ)
    (rot : ℕ → Bool)
    (hb : ∀ k ∈ A, x k + wd k (rot k) ≤ s ∧ y k + ht k (rot k) ≤ s)
    (hs : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (rot k) ≤ x l ∨ x l + wd l (rot l) ≤ x k ∨
      y k + ht k (rot k) ≤ y l ∨ y l + ht l (rot l) ≤ y k)
    (ha : (∑ k ∈ A, k * (k + 1)) = s * s) : CoversSquare A s := by
  let footprint (k : ℕ) : Finset (ℕ × ℕ) :=
    Finset.Ico (x k) (x k + wd k (rot k)) ×ˢ
      Finset.Ico (y k) (y k + ht k (rot k))
  let board := Finset.range s ×ˢ Finset.range s
  have memFoot {k i j : ℕ} : (i,j) ∈ footprint k ↔
      x k ≤ i ∧ i < x k + wd k (rot k) ∧
      y k ≤ j ∧ j < y k + ht k (rot k) := by
    simp [footprint, and_assoc]
  have cardFoot (k : ℕ) : (footprint k).card = k * (k + 1) := by
    cases h : rot k <;> simp [footprint, Finset.card_product, wd, ht, h, Nat.mul_comm]
  have disj : (A : Set ℕ).PairwiseDisjoint footprint := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h1 h2
    have a := memFoot.mp h1
    have b := memFoot.mp h2
    rcases hs k hk l hl hne with h | h | h | h <;> omega
  have inside : A.biUnion footprint ⊆ board := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp h
    have hc := memFoot.mp hmem
    have hh := hb k hk
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have cardUnion : (A.biUnion footprint).card = s * s := by
    rw [Finset.card_biUnion disj]
    simpa only [cardFoot] using ha
  have cardBoard : board.card = s * s := by
    simp [board, Finset.card_product]
  have coverEq : A.biUnion footprint = board := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [cardBoard, cardUnion]
  refine ⟨x, y, rot, hb, ?_⟩
  intro i hi j hj
  have m : (i,j) ∈ A.biUnion footprint := by
    rw [coverEq]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp m
  refine ⟨k, ⟨hk, memFoot.mp hcell⟩, ?_⟩
  rintro l ⟨hl,hm⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hl hk hne) (memFoot.mpr hm) hcell

private theorem exact_at (t : ℕ) : CoversSquare (labels t) (104 * (t + 2)) :=
  exact_cover (labels t) (104 * (t + 2)) (X t) (Y t) (Rot t)
    (bounds t) (separated t) (area t)

theorem mem_inventory (r k : ℕ) :
    k ∈ inventory r ↔ ∃ j ∈ scales, k = r*j-1 ∨ k = r*j := by
  constructor
  · intro hk
    obtain ⟨⟨j,b⟩, hm, he⟩ := Finset.mem_image.mp hk
    refine ⟨j, (Finset.mem_product.mp hm).1, ?_⟩
    cases b
    · exact Or.inl he.symm
    · exact Or.inr he.symm
  · rintro ⟨j, hj, h | h⟩
    · exact Finset.mem_image.mpr ⟨(j,false), Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,h.symm⟩
    · exact Finset.mem_image.mpr ⟨(j,true), Finset.mem_product.mpr ⟨hj,Finset.mem_univ _⟩,h.symm⟩

theorem inventory_card {r : ℕ} (hr : 2 ≤ r) : (inventory r).card = 24 := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, r = t + 2 := ⟨r-2, by omega⟩
  rw [← labels_eq, labels, Finset.card_image_of_injective _ (key_injective t)]
  simp

/-- For every integer scale starting at two, all cells of the specified square
have one owner among the 24 distinct consecutive-sided oblongs. -/
theorem covers {r : ℕ} (hr : 2 ≤ r) : CoversSquare (inventory r) (104*r) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, r = t + 2 := ⟨r-2, by omega⟩
  rw [← labels_eq]
  exact exact_at t

theorem tiles {r : ℕ} (hr : 2 ≤ r) : Tiles (inventory r) := by
  obtain ⟨x,y,rot,inside,unique⟩ := covers hr
  exact ⟨104*r, by omega, x, y, rot, inside, unique⟩

#print axioms mem_inventory
#print axioms inventory_card
#print axioms covers
#print axioms tiles

end W101.ScaledDomino104
