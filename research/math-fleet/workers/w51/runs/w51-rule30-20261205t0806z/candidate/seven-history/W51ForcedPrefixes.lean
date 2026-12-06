import W51ForcedHalf
import W51DriverExtension

/-! Exact finite encoding of the abstract western half in Hee-San's
R2. For a prescribed word, finite initial rows of width K and boundary
prefixes of length K have mutually inverse encoders. After imposing the
black-time law, the free data are exactly one bit at each white phase. -/
namespace W51.ForcedPrefixes
open W51.ForcedHalf

private def observed (w b : Nat → Bool) (t j : Nat) := if j=0 then b t else w t

def plane (w b : Nat → Bool) (t j : Nat) : Bool :=
  W51.DriverExtension.west (observed w b) j t

private theorem undo (x z : Bool) : x=xor (xor x z) z := by
  cases x <;> cases z <;> rfl

theorem plane_evolves (w b : Nat → Bool) : Evolves w (plane w b) := by
  constructor
  · intro t
    exact undo (b (t+1)) (b t || w t)
  · intro t j
    exact undo (plane w b (t+1) (j+1)) (plane w b t (j+1) || plane w b t j)

theorem prefix_local {w X Y} (ex : Evolves w X) (ey : Evolves w Y) (K : Nat)
    (initial : ∀ j, j<K → X 0 j=Y 0 j) (t j : Nat) (inside : j+t<K) : X t j=Y t j := by
  induction t generalizing j with
  | zero => exact initial j inside
  | succ t ih =>
    cases j with
    | zero => rw [ex.1,ey.1,ih 0 (by omega),ih 1 (by omega)]
    | succ j => rw [ex.2,ey.2,ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega)]

def pad {K : Nat} (f : Fin K → Bool) (n : Nat) : Bool :=
  if h : n<K then f ⟨n,h⟩ else false

def encode (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool) (i : Fin K) : Bool :=
  simulate w (pad initial) i.val 0

def decode (w : Nat → Bool) (K : Nat) (trace : Fin K → Bool) (j : Fin K) : Bool :=
  plane w (pad trace) 0 j.val

theorem encode_decode (w : Nat → Bool) (K : Nat) (trace : Fin K → Bool) :
    encode w K (decode w K trace)=trace := by
  let x := simulate w (pad (decode w K trace))
  let y := plane w (pad trace)
  have init (j : Nat) (hj : j<K) : x 0 j=y 0 j := by
    change (if h : j<K then decode w K trace ⟨j,h⟩ else false)=y 0 j
    rw [dif_pos hj]
    rfl
  funext i
  have e := prefix_local (simulate_evolves w _) (plane_evolves w (pad trace)) K init
    i.val 0 (by have hi := i.isLt; omega)
  change encode w K (decode w K trace) i=pad trace i.val at e
  simpa only [pad,dif_pos i.isLt] using e

theorem encode_injective (w : Nat → Bool) (K : Nat) (a b : Fin K → Bool)
    (same : encode w K a=encode w K b) : a=b := by
  classical
  funext j
  apply Classical.byContradiction
  intro ne
  have mismatch : pad a j.val≠pad b j.val := by
    simpa only [pad,dif_pos j.isLt] using ne
  obtain ⟨d,le,early⟩ := first_of_mismatch (pad a) (pad b) j.val mismatch
  have hd : d<K := by have hj := j.isLt; omega
  have diff := (first_observation (simulate_evolves w (pad a)) (simulate_evolves w (pad b))
    d 0 early).2
  have eq := congrFun same ⟨d,hd⟩
  apply diff
  change simulate w (pad a) d 0=simulate w (pad b) d 0 at eq
  simpa only [Nat.zero_add] using eq

theorem decode_encode (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool) :
    decode w K (encode w K initial)=initial :=
  encode_injective w K _ _ (encode_decode w K _)

def freeWord (w : Nat → Bool) {K : Nat}
    (bits : {i : Fin K // w i.val=false} → Bool) (i : Fin K) : Bool :=
  if h : w i.val=false then bits ⟨i,h⟩ else !w (i.val+1)

def allowedInitial (w : Nat → Bool) (K : Nat)
    (bits : {i : Fin K // w i.val=false} → Bool) :=
  decode w K (freeWord w bits)

def whiteReadings (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool)
    (i : {i : Fin K // w i.val=false}) : Bool := encode w K initial i.val

theorem black_law (w : Nat → Bool) (K : Nat)
    (bits : {i : Fin K // w i.val=false} → Bool) (i : Fin K) (black : w i.val=true) :
    encode w K (allowedInitial w K bits) i≠w (i.val+1) := by
  change encode w K (decode w K (freeWord w bits)) i≠_
  rw [encode_decode]
  have off : ¬w i.val=false := by rw [black]; decide
  rw [freeWord,dif_neg off]
  cases w (i.val+1) <;> decide

theorem recover_white (w : Nat → Bool) (K : Nat)
    (bits : {i : Fin K // w i.val=false} → Bool) :
    whiteReadings w K (allowedInitial w K bits)=bits := by
  funext i
  change encode w K (decode w K (freeWord w bits)) i.val=bits i
  rw [encode_decode,freeWord,dif_pos i.property]

theorem recover_initial (w : Nat → Bool) (K : Nat) (initial : Fin K → Bool)
    (avoid : ∀ i : Fin K, w i.val=true → encode w K initial i≠w (i.val+1)) :
    allowedInitial w K (whiteReadings w K initial)=initial := by
  apply encode_injective w K
  funext i
  change encode w K (decode w K (freeWord w (whiteReadings w K initial))) i=_
  rw [encode_decode,freeWord]
  split
  · rfl
  · rename_i lit
    have on : w i.val=true := by cases h : w i.val <;> simp_all
    have excluded := avoid i on
    cases e : encode w K initial i <;> cases b : w (i.val+1) <;> simp_all

/-- A finitely supported initial row can obey the prescribed law for
any requested initial horizon, for every driver. -/
theorem arbitrary_finite_survival (w : Nat → Bool) (K : Nat) :
    ∃ X, Evolves w X ∧ (∀ j, K≤j → X 0 j=false) ∧
      ∀ t, t<K → w t=true → X t 0≠w (t+1) := by
  let bits (_ : {i : Fin K // w i.val=false}) := false
  let initial := allowedInitial w K bits
  refine ⟨simulate w (pad initial),simulate_evolves w _,?_,?_⟩
  · intro j hj
    change (if h : j<K then initial ⟨j,h⟩ else false)=false
    exact dif_neg (by omega)
  · intro t ht on
    exact black_law w K bits ⟨t,ht⟩ on

#print axioms plane_evolves
#print axioms prefix_local
#print axioms encode_decode
#print axioms encode_injective
#print axioms decode_encode
#print axioms black_law
#print axioms recover_white
#print axioms recover_initial
#print axioms arbitrary_finite_survival
end W51.ForcedPrefixes
