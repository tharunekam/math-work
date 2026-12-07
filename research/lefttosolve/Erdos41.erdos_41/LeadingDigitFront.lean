module
prelude
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega

@[expose] public section
namespace Erdos41.LeadingDigitFront

def minimumIndex (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let j:=minimumIndex f n
    if f (n+1)<f j then n+1 else j

private theorem minimumIndex_spec (f : Nat → Int) (n : Nat) :
    minimumIndex f n≤n ∧ ∀ k, k≤n → f (minimumIndex f n)≤f k := by
  induction n with
  | zero =>
    constructor
    · exact Nat.le_refl _
    · intro k hk
      have eq : k=0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact Int.le_refl _
  | succ n ih =>
    unfold minimumIndex
    dsimp only
    split
    next lt =>
      constructor
      · exact Nat.le_refl _
      · intro k hk
        cases Nat.decEq k (n+1) with
        | isTrue eq => rw [eq]; exact Int.le_refl _
        | isFalse ne =>
          have h := ih.2 k (by omega)
          omega
    next ge =>
      constructor
      · exact Nat.le_trans ih.1 (Nat.le_succ _)
      · intro k hk
        cases Nat.decEq k (n+1) with
        | isTrue eq => rw [eq]; omega
        | isFalse ne => exact ih.2 k (by omega)

/-- An integer-weighted leading-bin prefix admits an anchor with low mass
discarded and a simultaneous lower bound on every subsequent prefix. -/
theorem anchor (W : Nat → Int) (endIndex : Nat) (A D : Int) (zero : W 0=0) :
    ∃ j, j≤endIndex ∧ A*W j≤D*(j:Int) ∧
      ∀ k, k≤endIndex → A*W j+D*(k:Int)≤A*W k+D*(j:Int) := by
  let f := fun k : Nat => A*W k - D*(k:Int)
  have cert := minimumIndex_spec f endIndex
  have hj := cert.1
  have hmin := cert.2
  refine ⟨minimumIndex f endIndex,hj,?_,?_⟩
  · have hh:=hmin 0 (Nat.zero_le _)
    simp only [f,zero,Int.mul_zero,Int.ofNat_zero,Int.sub_zero] at hh
    omega
  · intro k hk
    have hh:=hmin k hk
    dsimp only [f] at hh
    omega

end Erdos41.LeadingDigitFront
#print axioms Erdos41.LeadingDigitFront.anchor
