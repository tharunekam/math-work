import RegisteredBridge
import VerticalCost

open scoped MatrixGroups

namespace MO515077.RegisteredParityCost

open OMA.S_mo_515077
open MO515077.Registered

private theorem one_word (n : ℕ) : HasWordOfLength n 1 0 :=
  ⟨[], rfl, by simp, rfl⟩

def origin (n : ℕ) : Reached n := ⟨1, 0, one_word n⟩

def edge (n : ℕ) (v w : Reached n) : Prop :=
  ∃ a ∈ generators n, w.val = a * v.val

abbrev Word (n : ℕ) := OppositeParity.Word (edge n) (origin n)

private theorem prepend {n d : ℕ} {v a : SL(2, ZMod n)}
    (prior : HasWordOfLength n v d) (letter : a ∈ generators n) :
    HasWordOfLength n (a*v) (d+1) := by
  obtain ⟨w, len, letters, prod⟩ := prior
  refine ⟨a :: w, by simp [len], ?_, by simp [prod]⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact letter
  · exact letters x h

private theorem concrete_of_word {n d : ℕ} {x : Reached n}
    (w : Word n x d) : HasWordOfLength n x.val d := by
  induction w with
  | empty => exact one_word n
  | extend prev e ih =>
    obtain ⟨a, ha, eq⟩ := e
    rw [eq]
    exact prepend ih ha

private theorem word_of_list {n : ℕ} (v : List (SL(2, ZMod n)))
    (letters : ∀ a ∈ v, a ∈ generators n) (x : Reached n) (prod : x.val = v.prod) :
    Word n x v.length := by
  induction v generalizing x with
  | nil =>
    have h : x = origin n := Subtype.ext (by simpa [origin] using prod)
    subst x
    exact OppositeParity.Word.empty
  | cons a v ih =>
    have ht : ∀ b ∈ v, b ∈ generators n := fun b hb => letters b (List.mem_cons_of_mem a hb)
    let z : Reached n := ⟨v.prod, v.length, v, rfl, ht, rfl⟩
    have prior := ih ht z rfl
    apply OppositeParity.Word.extend prior
    exact ⟨a, letters a (List.mem_cons_self ..), by simpa [z] using prod⟩

theorem word_iff {n d : ℕ} {x : Reached n} :
    Word n x d ↔ HasWordOfLength n x.val d := by
  refine ⟨concrete_of_word, ?_⟩
  rintro ⟨w, rfl, letters, prod⟩
  exact word_of_list w letters x prod.symm

private theorem inverse_letter {n : ℕ} {a : SL(2, ZMod n)} (h : a ∈ generators n) :
    a⁻¹ ∈ generators n := by
  simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp

private theorem reverse_edge {n : ℕ} {x y : Reached n} (e : edge n x y) : edge n y x := by
  obtain ⟨a, ha, eq⟩ := e
  exact ⟨a⁻¹, inverse_letter ha, by rw [eq, inv_mul_cancel_left]⟩

private theorem distance_step {n : ℕ} {x y : Reached n} (e : edge n x y) :
    wordHeight n y ≤ wordHeight n x + 1 := by
  have shortest := (word_iff.mpr (Reachable.height_spec (HasWordOfLength n) x))
  exact Reachable.height_le _ y (word_iff.mp (OppositeParity.Word.extend shortest e))

/-- Any least opposite-parity spelling of an actual registered matrix has
an exact length equal to its ordinary distance plus one plus twice the
minimum number of descents from a horizontal endpoint. -/
theorem registered_vertical_minimum {n d : ℕ} (x : Reached n)
    (word : HasWordOfLength n x.val d) (opp : d % 2 ≠ wordHeight n x % 2)
    (minimal : ∀ e, HasWordOfLength n x.val e → e % 2 ≠ wordHeight n x % 2 → d ≤ e) :
    ∃ k, OppositeParity.Vertical (edge n) (wordHeight n) x k ∧
      d = wordHeight n x + 1 + 2*k ∧
      ∀ j, OppositeParity.Vertical (edge n) (wordHeight n) x j → k ≤ j := by
  apply OppositeParity.minimum_opposite_word (root := origin n)
  · exact Nat.eq_zero_of_le_zero (Reachable.height_le (HasWordOfLength n) (origin n) (one_word n))
  · intro y
    exact word_iff.mpr (Reachable.height_spec (HasWordOfLength n) y)
  · intro y e w
    exact Reachable.height_le _ y (word_iff.mp w)
  · intro v w e
    exact ⟨distance_step e, distance_step (reverse_edge e)⟩
  · exact word_iff.mpr word
  · exact opp
  · intro e w parity
    exact minimal e (word_iff.mp w) parity

#print axioms word_iff
#print axioms registered_vertical_minimum

end MO515077.RegisteredParityCost
