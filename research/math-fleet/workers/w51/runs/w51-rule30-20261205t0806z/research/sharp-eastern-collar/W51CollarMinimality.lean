import W51SharpAlternatingCollar

namespace W51.CollarMinimality
open W51.Rule30Line W51.SharpAlternatingCollar

abbrev Prescription := Fin 22 → Bool

def Matches (s : Prescription) (r : Int → Bool) : Prop :=
  ∀ j : Fin 22, s j = true → r ((j.val:Int)+1) = decide (j.val=5)

def Sufficient (s : Prescription) : Prop := ∀ r : Int → Bool, Matches s r → ∀ N : Nat,
  (∀ t < N, whole r t 0 = decide (t%2=1)) ↔ ∀ j < N, r (-(j:Int)) = decide (j%7=1)

def Mandatory (j : Fin 22) : Prop := j.val≠7 ∧ j.val≠9 ∧ j.val≠15 ∧ j.val≠19

instance (j : Fin 22) : Decidable (Mandatory j) := by unfold Mandatory; infer_instance

def Covers (s : Prescription) : Prop :=
  (∀ j, Mandatory j → s j = true) ∧ (s 7=true ∨ (s 15=true ∧ s 19=true))

private def shape (a b c d : Bool) (j : Fin 22) :=
  if j.val=7 then a else if j.val=9 then b else if j.val=15 then c
  else if j.val=19 then d else decide (j.val=5)

private theorem select_mode : ∀ a b c d : Bool, (a=false ∨ (c=false ∧ d=false)) →
    ∃ m : Fin 10, ∀ j : Fin 22, shape a b c d j = W51.RightCollar.lowBit m.val j.val := by
  decide +kernel

private theorem admissible {s : Prescription} {r : Int → Bool} (fix : Covers s)
    (h : Matches s r) : Admissible r := by
  have ok : r 8=false ∨ (r 16=false ∧ r 20=false) := by
    rcases fix.2 with first | ⟨third,fourth⟩
    · exact Or.inl (h 7 first)
    · exact Or.inr ⟨h 15 third, h 19 fourth⟩
  obtain ⟨m, hm⟩ := select_mode (r 8) (r 10) (r 16) (r 20) ok
  refine ⟨m, fun j => Eq.trans ?_ (hm j)⟩
  by_cases a : j.val=7
  · simp [shape,a]
  by_cases b : j.val=9
  · simp [shape,b]
  by_cases c : j.val=15
  · simp [shape,c]
  by_cases d : j.val=19
  · simp [shape,d]
  simpa only [shape, if_neg a, if_neg b, if_neg c, if_neg d] using h j (fix.1 j ⟨a,b,c,d⟩)

/-- Rows are indexed by the toggled eastern positions, the full finite eastern bitmap and the failing time. -/
private def examples : List (Nat × Nat × Nat) := [
  (1,33,1),
  (2,34,3),
  (4,36,3),
  (8,40,7),
  (16,48,7),
  (32,0,7),
  (64,8388704,79),
  (256,288,15),
  (1024,1056,19),
  (2048,2080,71),
  (4096,276828192,83),
  (8192,8224,23),
  (16384,16416,31),
  (65536,65568,39),
  (131072,131104,59),
  (262144,262176,55),
  (1048576,1048608,55),
  (2097152,2097184,63),
  (32896,32928,39),
  (524416,524448,63)]

private def e (k : Fin 20) := examples.getD k.val (0,0,0)
private def age (k : Fin 20) := (e k).2.2
private def edited (k : Fin 20) (j : Fin 22) := (e k).1.testBit j.val
private def example (k : Fin 20) (x : Int) : Bool :=
  if x≤0 then decide ((-x).toNat≤age k ∧ (-x).toNat%7=1)
  else (e k).2.1.testBit (x.toNat-1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_failures : ∀ k : Fin 20, reading (example k) (age k) ≠ decide (age k%2=1) := by
  decide +kernel

private theorem eastern : ∀ k : Fin 20, ∀ j : Fin 22, edited k j=false →
    example k ((j.val:Int)+1)=decide (j.val=5) := by decide +kernel

private theorem western (k : Fin 20) (j : Nat) (hj : j<age k+1) :
    example k (-(j:Int))=decide (j%7=1) := by
  rw [example, if_pos (by omega)]
  simp only [show (- -(j:Int)).toNat=j by omega, show j≤age k by omega, true_and]

private theorem hits {s : Prescription} (good : Sufficient s) (k : Fin 20) :
    ∃ j : Fin 22, s j=true ∧ edited k j=true := by
  apply Classical.byContradiction
  intro no
  have matches : Matches s (example k) := by
    intro j fixed
    apply eastern k j
    cases h : edited k j with
    | false => rfl
    | true => exact False.elim (no ⟨j,fixed,h⟩)
  have wall := (good (example k) matches (age k+1)).mpr (western k) (age k) (by omega)
  exact first_failures k ((reading_eq (example k) (age k)).trans wall)

private theorem single_at : ∀ j : Fin 22, Mandatory j →
    ∃ k : Fin 20, ∀ i : Fin 22, edited k i = decide (i=j) := by decide +kernel

private theorem pair1 : ∀ i : Fin 22, edited 18 i=true → i=7 ∨ i=15 := by decide +kernel
private theorem pair2 : ∀ i : Fin 22, edited 19 i=true → i=7 ∨ i=19 := by decide +kernel

/-- Of all prescriptions fixing a subset of the first 22 eastern values to the
single black cell at +6, exactly the supersets of the two minimal prescriptions work.
The four optional physical coordinates are +8, +10, +16, +20. -/
theorem classification (s : Prescription) : Sufficient s ↔ Covers s := by
  constructor
  · intro good
    constructor
    · intro j req
      obtain ⟨k, locator⟩ := single_at j req
      obtain ⟨i, fixed, bit⟩ := hits good k
      rw [locator i, decide_eq_true_eq] at bit
      exact bit ▸ fixed
    · by_cases fixed : s 7=true
      · exact Or.inl fixed
      · obtain ⟨i, hi, h1⟩ := hits good 18
        obtain ⟨j, hj, h2⟩ := hits good 19
        rcases pair1 i h1 with eq | eq
        · exact False.elim (fixed (eq ▸ hi))
        · rcases pair2 j h2 with eq' | eq'
          · exact False.elim (fixed (eq' ▸ hj))
          · exact Or.inr ⟨eq ▸ hi, eq' ▸ hj⟩
  · intro cover r match_r N
    exact admissible_iff r (admissible cover match_r) N

#print axioms classification
end W51.CollarMinimality
