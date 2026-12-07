import Std

/-! Three moving Rule 30 columns under an arbitrary pair of boundary signals.
The rows are numbered from the driven side. The seven Boolean parameters of a
triangular map record one flip at level zero, two at level one, and four at
level two. Only the parity of the last four flips is needed for the period. -/
namespace W51.ThreeLane

def bit (b : Bool) (i : Nat) : Nat := if b then 2^i else 0

def pair (u v : Bool) : Fin 4 :=
  ⟨(bit u 0+bit v 1)%4, Nat.mod_lt _ (by decide)⟩

def triple (a b c : Bool) : Fin 8 :=
  ⟨(bit a 0+bit b 1+bit c 2)%8, Nat.mod_lt _ (by decide)⟩

def update (e : Fin 4) (x : Fin 8) : Fin 8 :=
  let a := x.val.testBit 0
  let b := x.val.testBit 1
  let c := x.val.testBit 2
  let u := e.val.testBit 0
  let v := e.val.testBit 1
  triple (xor a (v || u)) (xor b (a || v)) (xor c (b || a))

def act (code : Fin 128) (x : Fin 8) : Fin 8 :=
  triple (xor (x.val.testBit 0) (code.val.testBit 0))
    (xor (x.val.testBit 1) (code.val.testBit (1+x.val%2)))
    (xor (x.val.testBit 2) (code.val.testBit (3+x.val%4)))

def encode (f : Fin 8 → Fin 8) : Fin 128 :=
  ⟨(bit ((f 0).val.testBit 0) 0 +
    bit ((f 0).val.testBit 1) 1 + bit ((f 1).val.testBit 1) 2 +
    bit ((f 0).val.testBit 2) 3 + bit ((f 1).val.testBit 2) 4 +
    bit ((f 2).val.testBit 2) 5 + bit ((f 3).val.testBit 2) 6)%128,
    Nat.mod_lt _ (by decide)⟩

def extend (code : Fin 128) (e : Fin 4) := encode (fun x => update e (act code x))

def sign (code : Fin 128) : Bool :=
  xor (xor (code.val.testBit 3) (code.val.testBit 4))
    (xor (code.val.testBit 5) (code.val.testBit 6))

set_option maxRecDepth 10000
set_option maxHeartbeats 0

theorem triple_update : ∀ u v a b c : Bool,
    update (pair u v) (triple a b c) =
      triple (xor a (v || u)) (xor b (a || v)) (xor c (b || a)) := by decide +kernel

theorem coordinates : ∀ a b c : Bool,
    (triple a b c).val.testBit 0=a ∧ (triple a b c).val.testBit 1=b ∧
      (triple a b c).val.testBit 2=c := by decide +kernel

theorem triple_injective : ∀ a b c x y z : Bool, triple a b c=triple x y z →
    a=x ∧ b=y ∧ c=z := by decide +kernel

theorem identity : ∀ x : Fin 8, act 0 x=x := by decide +kernel

theorem extend_act : ∀ code : Fin 128, ∀ e : Fin 4, ∀ x : Fin 8,
    act (extend code e) x=update e (act code x) := by decide +kernel

theorem extend_sign : ∀ code : Fin 128, ∀ e : Fin 4,
    sign (extend code e) = !(sign code) := by decide +kernel

theorem fourth : ∀ code : Fin 128, ∀ x : Fin 8, sign code=false →
    act code (act code (act code (act code x)))=x := by decide +kernel

/-- The exact action of a time interval on its three columns. -/
def codeAt (e : Nat → Fin 4) (start : Nat) : Nat → Fin 128
  | 0 => 0
  | k+1 => extend (codeAt e start k) (e (start+k))

theorem action_of_run (e : Nat → Fin 4) (row : Nat → Fin 8)
    (step : ∀ t, row (t+1)=update (e t) (row t)) (start k : Nat) :
    row (start+k)=act (codeAt e start k) (row start) := by
  induction k with
  | zero => exact (identity _).symm
  | succ k ih =>
    rw [Nat.add_succ,step,codeAt,extend_act,ih]

theorem sign_of_run (e : Nat → Fin 4) (start k : Nat) :
    sign (codeAt e start k) = decide (k%2=1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codeAt,extend_sign,ih]
    rcases Nat.mod_two_eq_zero_or_one k with even | odd
    · simp [show ¬k%2=1 by omega,show (k+1)%2=1 by omega]
    · simp [odd,show ¬(k+1)%2=1 by omega]

theorem same_block (e : Nat → Fin 4) (p : Nat) (clock : ∀ t, e (t+p)=e t)
    (start k : Nat) : codeAt e (start+p) k=codeAt e start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [codeAt,codeAt,ih,show start+p+k=start+k+p by omega,clock]

/-- Every pair of even-period inputs drives a three-column trace of period 4p. -/
theorem period_four (e : Nat → Fin 4) (row : Nat → Fin 8) (p : Nat)
    (even : p%2=0) (clock : ∀ t, e (t+p)=e t)
    (step : ∀ t, row (t+1)=update (e t) (row t)) (t : Nat) :
    row (t+4*p)=row t := by
  let c := codeAt e t p
  have h₁ := action_of_run e row step t p
  have h₂ := action_of_run e row step (t+p) p
  have h₃ := action_of_run e row step (t+p+p) p
  have h₄ := action_of_run e row step (t+p+p+p) p
  rw [same_block e p clock t p] at h₂
  rw [same_block e p clock (t+p) p,same_block e p clock t p] at h₃
  rw [same_block e p clock (t+p+p) p,same_block e p clock (t+p) p,
    same_block e p clock t p] at h₄
  have s : sign c=false := by
    dsimp only [c]
    rw [sign_of_run,even]
  rw [show t+4*p=t+p+p+p+p by omega,h₄,h₃,h₂,h₁]
  exact fourth c (row t) s

def sharpInput (t : Nat) : Fin 4 := if t%2=0 then 0 else 2

def sharpRow (t : Nat) := act (codeAt sharpInput 0 t) 0

/-- There is an actual period-two input whose entire three-column trace has
no positive period below eight. -/
theorem sharp_example :
    (∀ t, sharpRow (t+8)=sharpRow t) ∧
    (∀ p : Fin 8, 0<p.val → ∃ t : Fin 8, sharpRow (t.val+p.val)≠sharpRow t.val) := by
  constructor
  · have periodic (t : Nat) : sharpInput (t+2)=sharpInput t := by
      simp only [sharpInput,show (t+2)%2=t%2 by omega]
    have evolves (t : Nat) : sharpRow (t+1)=update (sharpInput t) (sharpRow t) := by
      change act (extend (codeAt sharpInput 0 t) (sharpInput (0+t))) 0=_
      simpa only [Nat.zero_add,sharpRow] using extend_act (codeAt sharpInput 0 t) (sharpInput (0+t)) 0
    exact period_four sharpInput sharpRow 2 (by decide) periodic evolves
  · decide +kernel

#print axioms triple_update
#print axioms coordinates
#print axioms triple_injective
#print axioms extend_act
#print axioms extend_sign
#print axioms fourth
#print axioms action_of_run
#print axioms period_four
#print axioms sharp_example
end W51.ThreeLane
