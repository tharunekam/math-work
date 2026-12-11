import PureNumericDefault

/-! A verified shared cache of the five Fermat tests at Mersenne moduli.
The fallback is exact, so the table is valid for arbitrary bases and cutoffs. -/
namespace E1052H3Ced9.FiveBaseCache
open WitegForest

structure Cache where
  count : Nat
  values : Nat

def checked (c : Cache) : Bool :=
  (List.range c.count).all fun j =>
    WitegFastPermit.Window.powers 5 (2^j-1) == c.values.testBit j

def powers (c : Cache) (p : Nat) : Bool :=
  let j := (p+1).log2
  if j < c.count ∧ 2^j = p+1 then c.values.testBit j
  else WitegFastPermit.Window.powers 5 p

theorem powers_eq (c : Cache) (hc : checked c = true) (p : Nat) :
    powers c p = WitegFastPermit.Window.powers 5 p := by
  unfold powers
  dsimp only
  split
  · rename_i h
    have mem : (p+1).log2 ∈ List.range c.count := List.mem_range.mpr h.1
    have val := beq_iff_eq.mp (List.all_eq_true.mp hc _ mem)
    have mod : 2^((p+1).log2)-1 = p := by omega
    simpa only [mod] using val.symm
  · rfl

def permit (c : Cache) (w p : Nat) : Bool :=
  WitegFastPermit.mask.testBit (p%210) && p%11!=0 && (p+1)%19!=0 &&
    decide (2100 ≤ p ∧ p≠w) && powers c p

theorem permit_eq (c : Cache) (hc : checked c = true) :
    permit c = WitegFastPermit.permit 5 := by
  funext w p
  simp only [permit, powers_eq c hc, WitegFastPermit.permit]

open WitegDyadicDirective WitegRawTerminals WitegStrictPools

def fastTable (c : Cache) (w e cut : Nat) : Packet :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  ((List.range (i+1)).map (w^·)).foldr
    (fun wi rest => join (build (if wi = 1 then permit c w else WitegFastPermit.permit 5 w)
      cut k (2*wi)) rest)
    ⟨[],Fraction.one⟩

theorem fastTable_eq (c : Cache) (hc : checked c = true) (w e cut : Nat) :
    fastTable c w e cut = WitegDyadicFast.fastTable w e cut := by
  simp only [fastTable, WitegDyadicFast.fastTable, permit_eq c hc, ite_self]

def run (cache : Cache) (P : Nat → Nat → Bool) (w e : Nat) (m : Mode)
    (cut code : Nat) : Bool :=
  forceConfig (makeConfig w e m) fun c => forcePacket (fastTable cache w e cut) fun p =>
    WitegPriceCache.withTable (valueAt c.tailCap p) 11 (e+2-11) fun price =>
      c.valid && decide (0 < w ∧ 4 < cut ∧ 0 < c.tailCap.den) &&
      (WitegPricesRun.decode P price c (e+2) ⟨2048,[31,223,607],Fraction.one⟩ code == some 0)

theorem run_eq (c : Cache) (hc : checked c = true) (P : Nat → Nat → Bool)
    (w e : Nat) (m : Mode) (cut code : Nat) :
    run c P w e m cut code = WitegDyadicSingle.run P w e m cut code := by
  simp only [run, WitegDyadicSingle.run, fastTable_eq c hc]

#print axioms powers_eq
#print axioms permit_eq
#print axioms fastTable_eq
#print axioms run_eq
end E1052H3Ced9.FiveBaseCache
