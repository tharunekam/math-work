import HookContentPathMinimum
import ReverseDivergence

namespace TableauFleet

/-- Decode the actual digit stream from a common starting cell. The value
at malformed/empty suffixes is immaterial for keys of outward paths. -/
def hcDecodePathKey (a : Cell) : List ℕ → List Cell
  | 0 :: rest => a :: hcDecodePathKey (hcRight a) rest
  | 2 :: rest => a :: hcDecodePathKey (hcDown a) rest
  | _ => [a]

private theorem outward_cons {z a : Cell} {xs : List Cell} (p : HCOutPath z a xs) :
    ∃ tail, xs = a :: tail := by
  cases p <;> exact ⟨_, rfl⟩

theorem HCOutPath.decode_key {z a : Cell} {xs : List Cell} (p : HCOutPath z a xs) :
    hcDecodePathKey a (hcPathKeyAux xs) = xs := by
  induction p with
  | done => rfl
  | @step a b xs move next ih =>
    obtain ⟨tail, rfl⟩ := outward_cons next
    rcases move with rfl | rfl
    · have first : hcPathKeyAux (a :: hcRight a :: tail) =
          0 :: hcPathKeyAux (hcRight a :: tail) := by simp [hcPathKeyAux, hcRight]
      rw [first]
      exact congrArg (List.cons a) ih
    · have first : hcPathKeyAux (a :: hcDown a :: tail) =
          2 :: hcPathKeyAux (hcDown a :: tail) := by simp [hcPathKeyAux, hcDown]
      rw [first]
      exact congrArg (List.cons a) ih

/-- The endpoint and the grid may differ. A common pivot and a common key
determine the entire successful reverse trace. -/
theorem hcBackPath_eq_of_key_eq {s₁ s₂ : Finset Cell} {t₁ t₂ : HCGrid} {o a b : Cell}
    {k l : ℕ} {p q : List Cell} (hp : hcBackPath s₁ t₁ o k a = some p)
    (hq : hcBackPath s₂ t₂ o l b = some q) (keys : hcPathKey p = hcPathKey q) : p = q := by
  have dp := (hcBackPath_trace s₁ t₁ o k a p hp).outward.decode_key
  have dq := (hcBackPath_trace s₂ t₂ o l b q hq).outward.decode_key
  apply List.reverse_inj.mp
  exact dp.symm.trans ((congrArg (hcDecodePathKey o) keys).trans dq)

private theorem mapM_some_of_total {A B : Type*} (f : A → Option B) (xs : List A)
    (total : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a xs ih =>
    obtain ⟨b, hb⟩ := total a List.mem_cons_self
    obtain ⟨ys, hy⟩ := ih (fun x hx => total x (List.mem_cons_of_mem a hx))
    exact ⟨b::ys, by simp [List.mapM_cons, hb, hy]⟩

/-- When every enrolled source has a trace and there is at least one
enrolled source, the actual traversal and selection succeed. -/
theorem hcPickPath_exists_of_total {s : Finset Cell} {t h : HCGrid} {o c : Cell}
    (enrolled : hcEnrolled s h o c)
    (total : ∀ x, hcEnrolled s h o x → ∃ q, hcCandidatePath s t h o x q) :
    ∃ p, hcPickPath s t h o = some p := by
  let cells := (hcColumnOrder s).filter fun x =>
    decide (x.2 = o.2 ∧ o.1 ≤ x.1 ∧ h x ≤ 0)
  let f (x : Cell) := if hcHookStart h o x ∈ s then
    hcBackPath s t o (s.card+1) (hcHookStart h o x) else none
  have mem (x : Cell) : x ∈ cells ↔ hcEnrolled s h o x := by simp [cells, hcEnrolled]
  have all : ∀ x ∈ cells, ∃ q, f x = some q := by
    intro x hx
    obtain ⟨q, tr⟩ := total x ((mem x).mp hx)
    exact ⟨q, by simpa only [f, if_pos tr.2.1] using tr.2.2⟩
  have hc : c ∈ cells := (mem c).mpr enrolled
  change ∃ p, (cells.mapM f).bind (fun ps => match ps with
    | [] => none | first::tail => some (tail.foldl hcEarlierPath first)) = some p
  cases he : cells with
  | nil => simp [he] at hc
  | cons a tail =>
    have hf : ∃ b, f a = some b := all a (by simp [he])
    obtain ⟨b, hb⟩ := hf
    obtain ⟨ys, hys⟩ := mapM_some_of_total f tail
      (fun x hx => all x (by simpa [he] using (List.mem_cons_of_mem a hx)))
    exact ⟨ys.foldl hcEarlierPath b, by simp [List.mapM_cons, hb, hys]⟩

/-- Any enrolled successful path whose key precedes or ties all enrolled
paths is the actual output of HC*, provided every enrolled source succeeds.
There is no uniqueness hypothesis on the keys. -/
theorem hcPickPath_eq_of_minimum {s : Finset Cell} {t h : HCGrid} {o c : Cell} {q : List Cell}
    (hq : hcCandidatePath s t h o c q)
    (total : ∀ x, hcEnrolled s h o x → ∃ p, hcCandidatePath s t h o x p)
    (least : ∀ x p, hcCandidatePath s t h o x p →
      compare (hcPathKey q) (hcPathKey p) ≠ .gt) :
    hcPickPath s t h o = some q := by
  obtain ⟨p, picked⟩ := hcPickPath_exists_of_total hq.1 total
  obtain ⟨d, hp⟩ := (hcPickPath_minimum s t h o p picked).1
  have h₁ := hcPickPath_le_candidate picked hq
  have h₂ := least d p hp
  have eq : hcPathKey p = hcPathKey q := Std.LawfulEqOrd.compare_eq_iff_eq.mp
    (Std.OrientedCmp.isLE_antisymm (Ordering.ne_gt_iff_isLE.mp h₁)
      (Ordering.ne_gt_iff_isLE.mp h₂))
  exact (hcBackPath_eq_of_key_eq hp.2.2 hq.2.2 eq) ▸ picked

end TableauFleet
