import Init

namespace Owner36Anchor

/-- Inclusion of finite sets of anchor residues represented by natural numbers. -/
def Sub (a b : Nat) : Prop := ∀ j, a.testBit j = true → b.testBit j = true

theorem sub_refl (a : Nat) : Sub a a := fun _ h => h

theorem sub_trans {a b c : Nat} (h : Sub a b) (k : Sub b c) : Sub a c :=
  fun j hj => k j (h j hj)

def push (allowed acc j : Nat) : Nat :=
  if allowed.testBit j then acc ||| (1 <<< j) else acc

private theorem singleBit (i j : Nat) :
    (1 <<< i).testBit j = true ↔ j=i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

private theorem pushSpec (allowed acc i j : Nat) :
    (push allowed acc i).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j=i) := by
  unfold push
  split
  · rename_i h
    rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
    constructor
    · rintro (ha|rfl)
      · exact Or.inl ha
      · exact Or.inr ⟨h,rfl⟩
    · rintro (ha|⟨_,e⟩)
      · exact Or.inl ha
      · exact Or.inr e
  · rename_i h
    constructor
    · exact Or.inl
    · rintro (h0|⟨bit,rfl⟩)
      · exact h0
      · exact False.elim (h bit)

theorem scanSpec (allowed : Nat) (xs : List Nat) (acc j : Nat) :
    (xs.foldl (push allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨ (allowed.testBit j = true ∧ j ∈ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,pushSpec,List.mem_cons]
    grind

private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem saturated (allowed : Nat) (xs : List Nat) :
    xs.foldl (push allowed) allowed = allowed := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [scanSpec]
  exact ⟨fun h => h.elim id And.left, Or.inl⟩

/-- The early exit exactly matches the existing candidate-mask fold. -/
def step (allowed acc : Nat) (xs : List Nat) : Nat :=
  if acc=allowed then acc else xs.foldl (push allowed) acc

theorem step_eq (allowed acc : Nat) (xs : List Nat) :
    step allowed acc xs = xs.foldl (push allowed) acc := by
  unfold step
  split
  · rename_i e
    subst acc
    exact (saturated _ _).symm
  · rfl

theorem groupSpec (allowed : Nat) (groups : List (List Nat)) (acc j : Nat) :
    (groups.foldl (step allowed) acc).testBit j = true ↔
      acc.testBit j = true ∨
        (allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs) := by
  induction groups generalizing acc with
  | nil => simp
  | cons xs groups ih =>
    rw [List.foldl_cons,ih,step_eq,scanSpec]
    simp only [List.mem_cons]
    grind

def restrict (groups : List (List Nat)) (allowed : Nat) : Nat :=
  groups.foldl (step allowed) 0

theorem restrictSpec (groups : List (List Nat)) (allowed j : Nat) :
    (restrict groups allowed).testBit j = true ↔
      allowed.testBit j = true ∧ ∃ xs ∈ groups, j ∈ xs := by
  simp [restrict,groupSpec]

theorem restrict_sub (groups : List (List Nat)) (a : Nat) : Sub (restrict groups a) a :=
  fun j h => ((restrictSpec _ _ j).mp h).1

theorem restrict_mono (groups : List (List Nat)) {a b : Nat} (h : Sub a b) :
    Sub (restrict groups a) (restrict groups b) := by
  intro j hj
  obtain ⟨bit,present⟩ := (restrictSpec _ _ _).mp hj
  exact (restrictSpec _ _ _).mpr ⟨h j bit,present⟩

/-- A sequence of pivot tests intersects their individual anchor sets. -/
def applyMasks (families : List (List (List Nat))) (a : Nat) : Nat :=
  families.foldl (fun previous groups => restrict groups previous) a

theorem applyMasksSpec (families : List (List (List Nat))) (a j : Nat) :
    (applyMasks families a).testBit j = true ↔ a.testBit j = true ∧
      ∀ groups ∈ families, ∃ xs ∈ groups, j ∈ xs := by
  induction families generalizing a with
  | nil => simp [applyMasks]
  | cons g gs ih =>
    change (applyMasks gs (restrict g a)).testBit j = true ↔ _
    rw [ih,restrictSpec]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨⟨ha,hg⟩,tail⟩
      refine ⟨ha,?_⟩
      intro group member
      rcases member with rfl | ht
      · exact hg
      · exact tail group ht
    · rintro ⟨ha,all⟩
      exact ⟨⟨ha,all g (Or.inl rfl)⟩,fun group hg => all group (Or.inr hg)⟩

theorem selectPivots {all chosen : List (List (List Nat))} {a b : Nat}
    (included : ∀ g ∈ chosen, g ∈ all) (allowed : Sub a b) :
    Sub (applyMasks all a) (applyMasks chosen b) := by
  intro j hj
  obtain ⟨ha,full⟩ := (applyMasksSpec _ _ _).mp hj
  exact (applyMasksSpec _ _ _).mpr ⟨allowed j ha,fun g hg => full g (included g hg)⟩

theorem scanCandidates {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && ok x then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      simp [hx, ha, push]

private theorem pushPresent (a k : Nat) (present : a.testBit k = true) :
    a ||| (1 <<< k) = a := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  rw [Nat.testBit_or, Bool.or_eq_true_iff, singleBit]
  constructor
  · rintro (already|rfl)
    · exact already
    · exact present
  · exact Or.inl

theorem scanFresh {α : Type} (allowed : Nat) (key : α → Nat) (ok : α → Bool)
    (xs : List α) (acc : Nat) :
    xs.foldl (fun a x => if allowed.testBit (key x) && !a.testBit (key x) && ok x
      then a ||| (1 <<< key x) else a) acc =
      ((xs.filter ok).map key).foldl (push allowed) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    cases hx : ok x <;> cases ha : allowed.testBit (key x) <;>
      cases hp : acc.testBit (key x) <;> simp [hx, ha, hp, push, pushPresent]

/-- One list of prospective modular anchors for each possible cofactor. -/
def anchorGroup {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (u : α) : List Nat :=
  match ranks u with
  | none => []
  | some r => (orbit.filter (valid r)).map (key u)

/-- The original candidate-mask update, including its early exit. -/
def orbitStep {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) : Nat :=
  if found=allowed then found else
    match ranks u with
    | none => found
    | some r =>
      orbit.foldl (fun acc x =>
        if allowed.testBit (key u x) && !acc.testBit (key u x) && valid r x then acc ||| (1 <<< key u x) else acc) found

theorem orbitStep_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed found : Nat) (u : α) :
    orbitStep ranks orbit key valid allowed found u =
      step allowed found (anchorGroup ranks orbit key valid u) := by
  by_cases h : found=allowed
  · simp [orbitStep,step,h]
  · cases hr : ranks u with
    | none => simp [orbitStep,step,anchorGroup,h,hr]
    | some r =>
      simp only [orbitStep,step,anchorGroup,if_neg h,hr]
      exact scanFresh _ _ _ _ _

theorem orbitFold_eq {α β γ : Type} (ranks : α → Option β) (orbit : List γ)
    (key : α → γ → Nat) (valid : β → γ → Bool) (allowed : Nat) (us : List α) (acc : Nat) :
    us.foldl (orbitStep ranks orbit key valid allowed) acc =
      (us.map (anchorGroup ranks orbit key valid)).foldl (step allowed) acc := by
  induction us generalizing acc with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldl_cons,List.map_cons]
    rw [orbitStep_eq,ih]

theorem restrict_zero (groups : List (List Nat)) : restrict groups 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply bool_ext
  simp [restrictSpec]

end Owner36Anchor
