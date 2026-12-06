import W51WallPreimages

/-! The sponsor's Rule30ZeroBoundary.back_fin_iff describes finite
preimages for a zero wall. Here the first forcing bit may be arbitrary.
The same outward recurrence yields the exact dichotomy between an
eventually white preimage and an eventually black preimage. -/
namespace W51.WallReverse

open W51.ForcedHalf

def recover (y : Nat → Bool) (wall boundary : Bool) : Nat → Bool × Bool
  | 0 => (wall,boundary)
  | j+1 =>
    let s := recover y wall boundary j
    (s.2,xor (y j) (s.2 || s.1))

private def inner (w : Nat → Bool) (X : Nat → Nat → Bool) (t : Nat) : Nat → Bool
  | 0 => w t
  | j+1 => X t j

private theorem undo {w X} (e : Evolves w X) (t j : Nat) :
    xor (X (t+1) j) (X t j || inner w X t j)=X t (j+1) := by
  have step : X (t+1) j=xor (X t (j+1)) (X t j || inner w X t j) := by
    cases j with
    | zero => exact e.1 t
    | succ k => exact e.2 t k
  rw [step]
  generalize X t (j+1)=a
  generalize (X t j || inner w X t j)=b
  cases a <;> cases b <;> rfl

theorem recovers {w X} (e : Evolves w X) (t : Nat) (j : Nat) :
    (recover (X (t+1)) (w t) (X t 0) j).2=X t j := by
  have pair (i : Nat) : recover (X (t+1)) (w t) (X t 0) i=(inner w X t i,X t i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [recover,ih]
      change (X t i,xor (X (t+1) i) (X t i || inner w X t i))=(X t i,X t (i+1))
      rw [undo e]
  exact congrArg Prod.snd (pair j)

/-- Beyond a finite target row, both recovered bits stabilize after
at most two more sites. The stabilized value is the disjunction of
the two bits at the last input to the transducer. -/
theorem settles (y : Nat → Bool) (w b : Bool) (W : Nat)
    (white : ∀ j, W≤j → y j=false) (k : Nat) :
    let s := recover y w b W
    recover y w b (W+2+k)=(s.2 || s.1,s.2 || s.1) := by
  dsimp only
  have step (j : Nat) (hj : W≤j) : recover y w b (j+1)=
      ((recover y w b j).2,(recover y w b j).2 || (recover y w b j).1) := by
    simp only [recover,white j hj,Bool.false_xor]
  induction k with
  | zero =>
    change recover y w b ((W+1)+1)=_
    rw [step (W+1) (by omega),step W (by omega)]
    cases recover y w b W with
    | mk l r => cases l <;> cases r <;> rfl
  | succ k ih =>
    rw [show W+2+(k+1)=(W+2+k)+1 by omega,step _ (by omega),ih]
    cases (recover y w b W).2 || (recover y w b W).1 <;> rfl

/-- Once the terminal row is white beyond W, a recovered black bit
at W propagates through every higher coordinate of its predecessor. -/
theorem black_tail {w X} (e : Evolves w X) (t W : Nat)
    (white : ∀ j, W≤j → X (t+1) j=false) (black : X t W=true) (i : Nat) :
    X t (W+i)=true := by
  induction i with
  | zero => exact black
  | succ i ih =>
    rw [show W+(i+1)=W+i+1 by omega,← undo e,white _ (by omega),ih] <;> rfl

theorem no_finite_predecessor {w X} (e : Evolves w X) (t W : Nat)
    (finite : ∃ K, ∀ j, K≤j → X t j=false)
    (white : ∀ j, W≤j → X (t+1) j=false)
    (bit : (recover (X (t+1)) (w t) (X t 0) W).2=true) : False := by
  obtain ⟨K,hK⟩ := finite
  have black : X t W=true := (recovers e t W).symm.trans bit
  have ray := black_tail e t W white black K
  rw [hK (W+K) (by omega)] at ray
  contradiction

def preimage (y : Nat → Bool) (wall boundary : Bool) (j : Nat) := (recover y wall boundary j).2

private theorem unxor (v g : Bool) : xor (xor v g) g=v := by
  cases v <;> cases g <;> rfl

/-- Recovering a whole row realizes every prescribed boundary bit;
spatial support is unrestricted in this inverse identity. -/
theorem preimage_step (y : Nat → Bool) (wall boundary : Bool) :
    step wall (preimage y wall boundary)=y := by
  funext j
  cases j with
  | zero => exact unxor (y 0) (boundary || wall)
  | succ j => exact unxor (y (j+1)) ((recover y wall boundary (j+1)).2 || (recover y wall boundary j).2)

#print axioms preimage_step
#print axioms recovers
#print axioms settles
#print axioms black_tail
#print axioms no_finite_predecessor
end W51.WallReverse
