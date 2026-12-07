module
prelude
public import SunOriginGrid
public import BatchTrial

@[expose] public section
namespace SunA154258.CertifiedMenuRow

structure Entry where
  displacement : Nat
  bits : Nat

def product (m : Nat) : List Entry → Nat
  | [] => 1
  | e::es => (m^2-e.displacement)*product m es

def union : List Entry → Nat
  | [] => 0
  | e::es => e.bits ||| union es

def facts (offset : Nat → Nat) : List Entry → Prop
  | [] => True
  | e::es => MaskedMenu.Covers offset (MaskedMenu.Reaches e.displacement) e.bits ∧ facts offset es

def arithmetic (m limit : Nat) (e : Entry) : Bool :=
  let p:=m^2-e.displacement
  decide (0<e.displacement ∧ e.displacement<m^2 ∧ 1<p ∧ p<limit*limit ∧ p%2=1)

/-- The product of all entries in a root's menu is a single divisor of the
global product. The global trial certificate therefore proves every selected residual prime. -/
theorem coverage (offset : Nat → Nat) (P limit m : Nat) (es : List Entry)
    (excluded : ∀ d, 2≤d → d<limit → d∣P → d=1)
    (batch : product m es∣P) (ranges : es.all (arithmetic m limit)=true) (rows : facts offset es) :
    MaskedMenu.Covers offset (FiniteMenu.Below FiniteUpper.value PrimeSquareGap.Prime m) (union es) := by
  induction es with
  | nil =>
    intro k h
    simp only [union,Nat.zero_testBit] at h
    cases h
  | cons e es ih =>
    have branch : (m^2-e.displacement)*product m es∣P := batch
    have head := Nat.dvd_trans (Nat.dvd_mul_right (m^2-e.displacement) _) branch
    have tail := Nat.dvd_trans (Nat.dvd_mul_left (product m es) _) branch
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ranges
    simp only [arithmetic, decide_eq_true_eq] at a
    obtain ⟨pos,small,lo,hi,odd⟩ := a
    apply MaskedMenu.union _ (ih tail b rows.2)
    exact MaskedMenu.at_root offset PrimeSquareGap.Prime m e.displacement e.bits rows.1
      pos small (BatchTrial.prime_of_product head lo hi excluded) odd

/-- A verified inverse for the complete divisor interval rules out every small factor. -/
theorem excluded_from_inverse (P inv exactFactor startExp : Nat)
    (full : BatchTrial.interval 2 startExp=exactFactor) (ok : (exactFactor*inv)%P=1) :
    ∀ d, 2≤d → d<2+2^startExp → d∣P → d=1 := by
  intro d lo hi dv
  exact BatchTrial.excludes P 2 startExp inv (full ▸ ok) d lo hi dv

#print axioms coverage
#print axioms excluded_from_inverse
end SunA154258.CertifiedMenuRow
