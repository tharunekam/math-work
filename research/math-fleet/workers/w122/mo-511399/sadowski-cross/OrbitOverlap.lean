/-! Equal-index intersection and interlacing of the two Sadowski Pell orbits. -/
namespace SadowskiCross

def forward (p : Int × Int) : Int × Int :=
  (1057*p.1 + 184*p.2 + 736, 6072*p.1 + 1057*p.2 + 4232)

def orbit (seed : Int × Int) : Nat → Int × Int
  | 0 => seed
  | j+1 => forward (orbit seed j)

theorem transport (j : Nat) :
    let A := orbit (4,27) j
    let B := orbit (47,274) j
    8*(33*B.1+23) = 41*(33*A.1+23)+231*A.2 ∧
    8*B.2 = 7*(33*A.1+23)+41*A.2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    dsimp only [orbit, forward] at *
    constructor <;> omega

theorem common_conjugate_mark (j : Nat) :
    let A := orbit (4,27) j
    let B := orbit (47,274) j
    (21*A.1+13+3*A.2)/2 = (21*B.1+13-3*B.2)/2 := by
  have h := transport j
  dsimp only at *
  have eqn : 21*(orbit (4,27) j).1+13+3*(orbit (4,27) j).2 =
      21*(orbit (47,274) j).1+13-3*(orbit (47,274) j).2 := by omega
  rw [eqn]

private theorem increasing (j : Nat) (p q : Int × Int) (ht : p.1 < q.1) (hs : p.2 < q.2) :
    (orbit p j).1 < (orbit q j).1 ∧ (orbit p j).2 < (orbit q j).2 := by
  induction j with
  | zero => exact ⟨ht,hs⟩
  | succ j ih =>
    dsimp only [orbit,forward] at *
    constructor <;> omega

theorem shift_seed (p : Int × Int) (j : Nat) : orbit p (j+1) = orbit (forward p) j := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg forward ih

theorem interlacing (j : Nat) :
    (orbit (4,27) j).1 < (orbit (47,274) j).1 ∧
    (orbit (47,274) j).1 < (orbit (4,27) (j+1)).1 := by
  rw [shift_seed]
  exact ⟨(increasing j (4,27) (47,274) (by decide) (by decide)).1,
    (increasing j (47,274) (forward (4,27)) (by decide) (by decide)).1⟩

#print axioms transport
#print axioms common_conjugate_mark
#print axioms shift_seed
#print axioms interlacing
end SadowskiCross
