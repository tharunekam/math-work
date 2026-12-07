module
prelude
public import RootedFrontier
@[expose] public section
namespace Erdos41.RootedFrontierPartition
open PrefixTransplant RootedFrontier

/-- Every supported row in the supplied frontier rules out a tail of this length. -/
def Dead (d : Nat → Nat) (depth steps : Nat) (rows : List (List Nat)) : Prop :=
  ∀ {P : Nat → Prop}, B3 P → ∀ r ∈ rows, Supported P r →
    ∀ xs, Supported P xs → xs.length = steps → Follows d depth r xs → False

theorem of_run {b : List Nat → Nat} {d : Nat → Nat} {depth steps : Nat}
    {rows : List (List Nat)} (book : List (List (List Nat)))
    (sound : ∀ {P : Nat → Prop}, B3 P → ∀ r, Supported P r → ∀ x,
      x ∉ r → (b r).testBit x = true → ¬P x)
    (h : run b d depth rows book = true) (l : book.length = steps) :
    Dead d depth steps rows := by
  intro P hp r hr hold xs hs hx hf
  exact refutes b (sound hp) d book depth rows r xs h hr hold hs (hx.trans l.symm) hf

theorem append {d : Nat → Nat} {depth steps : Nat} {left right : List (List Nat)}
    (hl : Dead d depth steps left) (hr : Dead d depth steps right) :
    Dead d depth steps (left ++ right) := by
  intro P hp r mem hs xs hxs len fits
  rcases List.mem_append.mp mem with h|h
  · exact hl hp r h hs xs hxs len fits
  · exact hr hp r h hs xs hxs len fits

private theorem mark_iff (xs : List Nat) (x : Nat) : (mark xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [mark]
  | cons y ys ih =>
    simp only [mark, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem step {d : Nat → Nat} {depth steps : Nat} {r kids : List Nat} (b : List Nat → Nat)
    (sound : ∀ {P : Nat → Prop}, B3 P → ∀ t, Supported P t → ∀ x,
       x ∉ t → (b t).testBit x = true → ¬P x)
    (cover : covered b (d (depth+1)) r kids = true)
    (children : Dead d (depth+1) steps (kids.map (fun x => x :: r))) :
    Dead d depth (steps+1) [r] := by
  intro P hp t ht hold xs hs len fits
  have ht' : t = r := List.mem_singleton.mp ht
  subst t
  cases xs with
  | nil => simp at len
  | cons x xs =>
    obtain ⟨above,hcap,tail⟩ := fits
    have hx := hs x (by simp)
    have fresh : x ∉ r := fun h => Nat.lt_irrefl _ (above x h)
    have hb : (b r).testBit x = false := by
      cases h : (b r).testBit x with
      | false => rfl
      | true => exact (sound hp r hold x fresh h hx).elim
    have hlo : (lowerMask r).testBit x = false := by
      cases r with
      | nil => simp [lowerMask]
      | cons y ys =>
        have hy := above y (by simp)
        simp [lowerMask, show ¬ x < y+1 by omega]
    have hm : x ∈ kids := by
      apply (mark_iff kids x).mp
      unfold covered at cover
      have he := congrArg (fun m : Nat => m.testBit x) (beq_iff_eq.mp cover)
      simpa [show x < d (depth+1) + 1 by omega, hlo, hb] using he
    apply children hp (x::r) (List.mem_map.mpr ⟨x,hm,rfl⟩) _ xs _ _ tail
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hold y hy
    · exact fun y hy => hs y (List.mem_cons_of_mem _ hy)
    · simpa using len

end Erdos41.RootedFrontierPartition
#print axioms Erdos41.RootedFrontierPartition.step
