module
prelude
public import ResidualMomentArithmetic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.List.Range
@[expose] public section
namespace Erdos41.SevenFourMomentUnique
open ResidualMomentArithmetic

private theorem old_clear (xs : List Nat) (mask : Nat) (h : freshCodes xs mask=true)
    (v : Nat) (hv : v∈xs) : mask.testBit v=false := by
  induction xs generalizing mask with
  | nil => simp at hv
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hv with rfl|ht
    · simpa using hh.1
    · have hl := ih (mask ||| 2^x) hh.2 ht
      rw [Nat.testBit_or] at hl
      cases hv' : mask.testBit v with
      | false => rfl
      | true => simp [hv'] at hl

private theorem distinct_codes (xs : List Nat) (mask : Nat) (h : freshCodes xs mask=true) :
    xs.Nodup := by
  induction xs generalizing mask with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    have hh := Bool.and_eq_true_iff.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hx
      have hh' := old_clear xs (mask ||| 2^x) hh.2 x hx
      simp [Nat.testBit_or] at hh'
    · exact ih (mask ||| 2^x) hh.2

private theorem map_injective_on {α : Type} (f : α → Nat) (l : List α)
    (h : (l.map f).Nodup) (a b : α) (ha : a∈l) (hb : b∈l) (he : f a=f b) : a=b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    rcases List.mem_cons.mp ha with ha0|hat
    · rcases List.mem_cons.mp hb with hb0|hbt
      · exact ha0.trans hb0.symm
      · exact (hh.1 (List.mem_map.mpr ⟨b,hbt,he.symm.trans (congrArg f ha0)⟩)).elim
    · rcases List.mem_cons.mp hb with hb0|hbt
      · exact (hh.1 (List.mem_map.mpr ⟨a,hat,he.trans (congrArg f hb0)⟩)).elim
      · exact ih hh.2 hat hbt

private theorem in_tuples (xs : List Nat) (p lo : Nat) (h : xs.Pairwise (·≤·))
    (bounds : ∀ x∈xs, lo≤x ∧ x<p) : xs∈tuples p xs.length lo := by
  induction xs generalizing lo with
  | nil => simp [tuples]
  | cons x xs ih =>
    have hb := bounds x (by simp)
    have hr : x∈List.range' lo (p-lo) := List.mem_range'.mpr ⟨x-lo, by omega, by omega⟩
    have hc := List.pairwise_cons.mp h
    apply List.mem_flatMap.mpr
    refine ⟨x,hr,List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    exact ih x hc.2 (fun y hy => ⟨hc.1 y hy,(bounds y (List.mem_cons_of_mem _ hy)).2⟩)

def code (xs : List Nat) : Nat :=
  pack 7 (([1,2,3,4] : List Nat).map (moment ⟨7,1,[0]⟩ xs))

/-- All five-term equalities of the four-coordinate prime-field moment chart are trivial. -/
theorem unique (a b : List Nat) (la : a.length=5) (lb : b.length=5)
    (pa : a.Pairwise (·≤·)) (pb : b.Pairwise (·≤·))
    (ha : ∀ x∈a, x<7) (hb : ∀ x∈b, x<7)
    (same : ∀ j∈([1,2,3,4] : List Nat), moment ⟨7,1,[0]⟩ a j=moment ⟨7,1,[0]⟩ b j) :
    a=b := by
  have hcodes : ((tuples 7 5 0).map code).Nodup := distinct_codes sevenCodes 0 seven.2
  apply map_injective_on code (tuples 7 5 0) hcodes a b
  · simpa [la] using in_tuples a 7 0 pa (fun x hx => ⟨Nat.zero_le _,ha x hx⟩)
  · simpa [lb] using in_tuples b 7 0 pb (fun x hx => ⟨Nat.zero_le _,hb x hx⟩)
  · have h1 := same 1 (by decide)
    have h2 := same 2 (by decide)
    have h3 := same 3 (by decide)
    have h4 := same 4 (by decide)
    simp [code,h1,h2,h3,h4]

end Erdos41.SevenFourMomentUnique
#print axioms Erdos41.SevenFourMomentUnique.unique
