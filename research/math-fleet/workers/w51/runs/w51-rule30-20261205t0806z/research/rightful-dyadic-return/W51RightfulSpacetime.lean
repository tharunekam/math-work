module

public import W51NormalizedEdge

@[expose] public section
namespace W51.RightfulSpacetime

open W51.RightfulReturn (evolve R)

def Evolves (S : Nat → Int → Bool) : Prop :=
  ∀ t i, S (t+1) i=xor (S t (i-1)) (S t i || S t (i+1))

private theorem outside {S : Nat → Int → Bool} (step : Evolves S)
    (white : ∀ i, 0<i → S 0 i=false) :
    ∀ t i, (t : Int)<i → S t i=false := by
  intro t
  induction t with
  | zero => exact white
  | succ t ih =>
    intro i h
    rw [step t i,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

private theorem edge {S : Nat → Int → Bool} (step : Evolves S)
    (white : ∀ i, 0<i → S 0 i=false) (black : S 0 0=true) :
    ∀ t, S t (t : Int)=true := by
  intro t
  induction t with
  | zero => exact black
  | succ t ih =>
    rw [step t,show (↑(t+1) : Int)-1=(t : Int) by omega,ih,
      outside step white t _ (by omega),outside step white t _ (by omega)]
    rfl

/-- The abstract edge row is every genuine full-line Rule 30 spacetime with
a first black site at zero viewed from its white right tail. -/
theorem represented {S : Nat → Int → Bool} (step : Evolves S)
    (white : ∀ i, 0<i → S 0 i=false) (black : S 0 0=true) :
    ∀ t j, evolve (fun k => S 0 (-(↑(k+1) : Int))) t j=S t ((t : Int)-j) := by
  intro t
  induction t with
  | zero =>
    intro j
    cases j with
    | zero => change true=S 0 0; exact black.symm
    | succ j =>
      change S 0 (-(↑(j+1) : Int))=S 0 ((0 : Int)-↑(j+1))
      rw [Int.zero_sub]
  | succ t ih =>
    intro j
    cases j with
    | zero =>
      change true=S (t+1) ((↑(t+1) : Int)-0)
      rw [Int.sub_zero,edge step white black]
    | succ j =>
      cases j with
      | zero =>
        change !(evolve _ t 1)=S (t+1) ((↑(t+1) : Int)-1)
        rw [ih 1,show (↑(t+1) : Int)-1=(t : Int) by omega,step,edge step white black]
        cases S t ((t : Int)-1) <;> rfl
      | succ j =>
        let x : Int := (↑(t+1) : Int)-↑(j+2)
        change xor (evolve _ t (j+2)) (evolve _ t (j+1) || evolve _ t j)=S (t+1) x
        rw [ih,ih,ih,step,show x-1=(t : Int)-↑(j+2) by dsimp [x]; omega,
          show x+1=(t : Int)-↑j by dsimp [x]; omega,
          show x=(t : Int)-↑(j+1) by dsimp [x]; omega]

/-- Construct the full line from any arbitrary interior sequence, including
infinite ones. The origin is the first black site of the white right tail. -/
def full (q : Nat → Bool) : Nat → Int → Bool
  | 0, i => if i=0 then true else if i<0 then q ((-i).toNat-1) else false
  | t+1, i => xor (full q t (i-1)) (full q t i || full q t (i+1))

theorem full_evolves (q : Nat → Bool) : Evolves (full q) := by intro t i; rfl

theorem full_white (q : Nat → Bool) (i : Int) (outside : 0<i) : full q 0 i=false := by
  simp only [full,if_neg (by omega : i≠0),if_neg (by omega : ¬i<0)]

theorem full_black (q : Nat → Bool) : full q 0 0=true := rfl

theorem full_realizes (q : Nat → Bool) (t j : Nat) :
    evolve q t j=full q t ((t : Int)-j) := by
  have initial : (fun k : Nat => full q 0 (-(↑(k+1) : Int)))=q := by
    funext k
    have nz : -(↑(k+1) : Int)≠0 := by omega
    have left : -(↑(k+1) : Int)<0 := by omega
    calc
      full q 0 (-(↑(k+1) : Int))=q ((-(-(↑(k+1) : Int))).toNat-1) := by
        simp only [full,if_neg nz,if_pos left]
      _=q k := congrArg q (by omega)
  have same := represented (full_evolves q) (full_white q) (full_black q) t j
  rw [initial] at same
  exact same

#print axioms full_realizes
#print axioms represented
end W51.RightfulSpacetime
