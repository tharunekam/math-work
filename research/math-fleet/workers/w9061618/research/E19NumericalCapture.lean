import E19GeometricExtension
import E19MarkedSelection

namespace E19NumericalCapture
open E19MaskKey E19Select E19Unordered E19GeometricExtension

abbrev sig (rows : List Nat) (x : Nat) := E19Incidence.signature (old rows) x

private theorem equal_types (rows : List Nat) (x y : Nat) :
    key x rows = key y rows ↔ sig rows x = sig rows y := by
  constructor
  · intro h
    funext i
    apply propext
    have bit : entry rows i x = entry rows i y := by
      simpa only [bit_key] using congrArg (fun n : Nat => n.testBit i) h
    exact Bool.eq_iff_iff.mp bit
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [bit_key,bit_key]
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun h i))

private noncomputable def readKey (rows : List Nat) (t : Nat → Prop) : Nat := by
  classical
  exact if h : ∃ x, sig rows x = t then key (Classical.choose h) rows else 0

private theorem readKey_of_point (rows : List Nat) (x : Nat) :
    readKey rows (sig rows x) = key x rows := by
  classical
  have h : ∃ z, sig rows z = sig rows x := ⟨x,rfl⟩
  simp only [readKey,dif_pos h]
  exact (equal_types rows _ _).mpr (Classical.choose_spec h)

/-- The actual numerical signature representatives determine which old sites are
selected. In particular, no assumption of a successful pruning test or a known
point bijection is needed to find an equivalent candidate. -/
theorem capture_from_keys (rows : List Nat) (mask width size minimum cost : Nat)
    (available : List Site) (fresh : List Nat) (site : Nat → Nat)
    (rowKey : ∀ a ∈ available, a.1 = key a.2 rows)
    (noDuplicates : available.Pairwise (fun a b => a.1 ≠ b.1))
    (listed : ∀ x, (∃ i, old rows i x) → (key x rows,site (key x rows)) ∈ available)
    (assigned : ∀ a ∈ available, a.2 = site a.1)
    (occupied : ∀ a ∈ available, ∃ i, a.1.testBit i = true)
    (representativeKey : ∀ x, key (site (key x rows)) rows = key x rows)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (freshND : fresh.Nodup)
    (freshSpec : ∀ x, x ∈ fresh ↔ mask.testBit x = true ∧ ∀ i, ¬old rows i x)
    (sizeCount : size = (E19MarkedSelection.marked rows mask available).length + fresh.length)
    (smallLines : ∀ m ∈ rows, m < 2^width) (newBound : mask < 2^12)
    (minimumSize : minimum ≤ size) (sizeLimit : size < 6)
    (fits : width + fresh.length ≤ 12)
    (budget : cost + (size * (size - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions available width minimum cost, Equivalent 12 (mask :: rows) (m :: rows) := by
  let rep (t : Nat → Prop) := site (readKey rows t)
  have repType (x : Nat) : sig rows (rep (sig rows x)) = sig rows x := by
    apply (equal_types rows _ _).mp
    simpa only [rep,readKey_of_point] using representativeKey x
  have reps (y : Nat) :
      y ∈ (E19MarkedSelection.marked rows mask available).map Prod.snd ↔
      ∃ x, mask.testBit x = true ∧ (∃ i, old rows i x) ∧ rep (sig rows x) = y := by
    simpa only [rep,readKey_of_point,old] using
      E19MarkedSelection.representative_sites rows mask available site listed assigned occupied y
  exact capture rows mask width size minimum cost available _ fresh rep repType linear
    (E19MarkedSelection.visited rows mask available rowKey noDuplicates linear) reps
    freshND freshSpec sizeCount smallLines newBound minimumSize sizeLimit fits budget

end E19NumericalCapture
#print axioms E19NumericalCapture.capture_from_keys
