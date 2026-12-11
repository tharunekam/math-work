import PureNumericDefault

/-! Checked finite cache for the base-three tests in the inherited exact verifier. -/
namespace E1052H3Ced9.Computation
open WitegForest

def power (p : Nat) : Bool :=
  WitegFastPermit.Window.expWindow 32 3 p ((p-1).log2/5+1) (p-1) == 1

structure Cache where
  buckets : Nat
  slots : Nat
  saltBits : Nat
  keyBits : Nat
  salts : Nat
  keys : Nat
  values : Nat

def field (bank width slot : Nat) := (bank >>> (width*slot)) % (2^width)
def index (c : Cache) (p : Nat) :=
  ((p/c.buckets) + field c.salts c.saltBits (p%c.buckets))%c.slots
def key (c : Cache) (i : Nat) := field c.keys c.keyBits i
def checked (c : Cache) :=
  (List.range c.slots).all fun i =>
    key c i == 0 || (power (key c i) == c.values.testBit i)
def cachedPower (c : Cache) (p : Nat) :=
  let i := index c p
  if i<c.slots ∧ 0<p ∧ key c i=p then c.values.testBit i else power p

theorem cachedPower_eq (c : Cache) (hc : checked c=true) (p : Nat) :
    cachedPower c p=power p := by
  unfold cachedPower
  dsimp only
  split
  · rename_i h
    obtain ⟨hi,hp,eq⟩ := h
    have mem : index c p ∈ List.range c.slots := List.mem_range.mpr hi
    have val := List.all_eq_true.mp hc _ mem
    simp only [Bool.or_eq_true,beq_iff_eq,eq] at val
    rcases val with zero | exact
    · omega
    · exact exact.symm
  · rfl

def single (c : Cache) (w p : Nat) :=
  WitegFastPermit.mask.testBit (p%210) && p%11!=0 && (p+1)%19!=0 &&
    decide (2100≤p ∧ p≠w) && cachedPower c p
def filter (c : Cache) (w p : Nat) :=
  (decide (188191 < p) || !WitegSingleExceptions.moduli.contains p) && single c w p

theorem filter_eq (c : Cache) (hc : checked c=true) :
    filter c = WitegSingleExceptions.filter := by
  funext w p
  simp only [filter,single,cachedPower_eq c hc,power,
    WitegSingleExceptions.filter,WitegSuperset.single]

def test (c : Cache) (m : Mode) (w cell : Nat) : Bool :=
  WitegDyadicSingle.run (filter c) w 53 m
    (2^(cell%128)) (WitegNumericInstructions.expand (cell >>> 7))

theorem test_eq (c : Cache) (hc : checked c=true) (m : Mode) (w cell : Nat) :
    test c m w cell = WitegNumericInstructions.test m w cell := by
  simp only [test,filter_eq c hc,WitegNumericInstructions.test]

#print axioms cachedPower_eq
#print axioms filter_eq
#print axioms test_eq
end E1052H3Ced9.Computation
