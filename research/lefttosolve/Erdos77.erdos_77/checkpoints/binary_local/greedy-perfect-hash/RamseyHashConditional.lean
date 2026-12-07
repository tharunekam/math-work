prelude
import Init.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Omega

namespace Erdos77HashConditional

abbrev Symbol := Fin 5

/-- Sum over the five possible values of the next hash assignment. -/
def fiveSum (f : Symbol → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

private theorem fiveSum_mul (f : Symbol → Nat) (a : Nat) :
    fiveSum (fun z => f z * a) = fiveSum f * a := by
  simp [fiveSum, Nat.add_mul]

private theorem fiveSum_const_mul (a : Nat) (f : Symbol → Nat) :
    fiveSum (fun z => a * f z) = a * fiveSum f := by
  simp [fiveSum, Nat.mul_add]

private theorem fiveSum_plus (f g : Symbol → Nat) :
    fiveSum (fun z => f z + g z) = fiveSum f + fiveSum g := by
  simp only [fiveSum]
  omega

def factor (seen : Option Symbol) (wanted : Symbol) : Nat :=
  match seen with
  | none => 1
  | some actual => if actual = wanted then 5 else 0

private theorem factor_sum : ∀ z : Symbol, fiveSum (fun c => factor (some c) z) = 5 := by
  decide +kernel

/-- A cylinder lists the row and color required at each specified position. -/
def weight {α : Type} (col : α → Option Symbol) : List (α × Symbol) → Nat
  | [] => 1
  | p :: ps => factor (col p.1) p.2 * weight col ps

def assign {α : Type} [DecidableEq α] (col : α → Option Symbol) (x : α) (z : Symbol) (y : α) :
    Option Symbol := if y = x then some z else col y

private theorem weight_unchanged {α : Type} [DecidableEq α] (col : α → Option Symbol)
    (x : α) (z : Symbol) (ps : List (α × Symbol))
    (outside : x ∉ ps.map Prod.fst) : weight (assign col x z) ps = weight col ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have ne : p.1 ≠ x := fun h => outside (by simp [h])
    have tail : x ∉ ps.map Prod.fst := fun h => outside (by simp [h])
    rw [weight,weight,ih tail]
    simp [assign,ne]

/-- Revealing a fresh row preserves the five-way mean on cylinders whose
row labels are pairwise distinct. -/
theorem weight_mean {α : Type} [DecidableEq α] (col : α → Option Symbol) (x : α)
    (fresh : col x = none) (ps : List (α × Symbol)) (distinct : (ps.map Prod.fst).Nodup) :
    fiveSum (fun z => weight (assign col x z) ps) = 5 * weight col ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h := List.nodup_cons.mp (show (p.1 :: ps.map Prod.fst).Nodup from distinct)
    by_cases eq : p.1 = x
    · have out : x ∉ ps.map Prod.fst := eq ▸ h.1
      have term (z : Symbol) : weight (assign col x z) (p :: ps) =
          factor (some z) p.2 * weight col ps := by
        rw [weight, weight_unchanged col x z ps out]
        simp [assign, eq]
      rw [show (fun z => weight (assign col x z) (p :: ps)) =
          (fun z => factor (some z) p.2 * weight col ps) from funext term,
          fiveSum_mul, factor_sum, weight, eq, fresh]
      simp [factor]
    · have term (z : Symbol) : weight (assign col x z) (p :: ps) =
          factor (col p.1) p.2 * weight (assign col x z) ps := by simp [weight, assign, eq]
      rw [show (fun z => weight (assign col x z) (p :: ps)) =
          (fun z => factor (col p.1) p.2 * weight (assign col x z) ps) from funext term,
          fiveSum_const_mul, ih h.2, weight]
      exact Nat.mul_left_comm _ _ _

def score {α : Type} (col : α → Option Symbol) : List (List (α × Symbol)) → Nat
  | [] => 0
  | ps :: rest => weight col ps + score col rest

theorem score_mean {α : Type} [DecidableEq α] (col : α → Option Symbol) (x : α)
    (fresh : col x = none) (events : List (List (α × Symbol)))
    (distinct : ∀ p ∈ events, (p.map Prod.fst).Nodup) :
    fiveSum (fun z => score (assign col x z) events) = 5 * score col events := by
  induction events with
  | nil => rfl
  | cons p ps ih =>
    change fiveSum (fun z => weight (assign col x z) p + score (assign col x z) ps) = _
    rw [fiveSum_plus, weight_mean col x fresh p (distinct _ (by simp)),
      ih (fun q h => distinct _ (by simp [h])), score, Nat.mul_add]

private theorem some_above (f : Symbol → Nat) (a : Nat) (h : fiveSum f = 5 * a) :
    ∃ z, a ≤ f z := by
  by_cases p0 : a ≤ f 0
  · exact ⟨0,p0⟩
  by_cases p1 : a ≤ f 1
  · exact ⟨1,p1⟩
  by_cases p2 : a ≤ f 2
  · exact ⟨2,p2⟩
  by_cases p3 : a ≤ f 3
  · exact ⟨3,p3⟩
  exact ⟨4,by unfold fiveSum at h; omega⟩

/-- Successive assignments preserve old choices and attain the initial
aggregate score for any finite collection of distinct-row cylinders. -/
theorem complete_above {α : Type} [DecidableEq α] (events : List (List (α × Symbol)))
    (distinct : ∀ p ∈ events, (p.map Prod.fst).Nodup) (rows : List α)
    (col : α → Option Symbol) :
    ∃ next : α → Option Symbol, score col events ≤ score next events ∧
      (∀ x, (col x).isSome → next x = col x) ∧
      (∀ x ∈ rows, (next x).isSome) := by
  induction rows generalizing col with
  | nil => exact ⟨col,Nat.le_refl _,fun _ _ => rfl,by simp⟩
  | cons x xs ih =>
    cases hx : col x with
    | some val =>
      obtain ⟨next,large,keep,assigned⟩ := ih col
      refine ⟨next,large,keep,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · subst y
        rw [keep x (by simp [hx]),hx]
        rfl
      · exact assigned _ e
    | none =>
      obtain ⟨z,hz⟩ := some_above _ _ (score_mean col x hx events distinct)
      obtain ⟨next,large,keep,assigned⟩ := ih (assign col x z)
      have now : assign col x z x = some z := by simp [assign]
      refine ⟨next,Nat.le_trans hz large,?_,?_⟩
      · intro y hy
        have ne : y ≠ x := by intro e; subst y; simp [hx] at hy
        have same : assign col x z y = col y := by simp [assign,ne]
        exact (keep y (by simpa only [same] using hy)).trans same
      · intro y hy
        rcases List.mem_cons.mp hy with e | e
        · subst y
          rw [keep x (by simp [now]),now]
          rfl
        · exact assigned _ e

end Erdos77HashConditional

#print axioms Erdos77HashConditional.weight_mean
#print axioms Erdos77HashConditional.score_mean
#print axioms Erdos77HashConditional.complete_above
