module
public import WitegOneShot
@[expose] public section
namespace WitegFastPermit
namespace Window
def binaryPowers (p : Nat) :=
  [2,3,5,7,11].all (fun a => WitegPrimitive.expStep a p ((p-1).log2+1) (p-1) == 1)

open WitegStrictPools WitegForest WitegDonorFilter
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def expWindow (radix a m fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 1%m) (fun _ go e =>
    forceNat (go (e/radix)) fun x => (x^radix * a^(e%radix))%m) fuel

private theorem reduced_power_mul (x r b m : Nat) :
    ((x%m)^r*b)%m = (x^r*b)%m := by
  calc
    _ = (((x%m)^r)%m*(b%m))%m := Nat.mul_mod _ _ _
    _ = ((x^r%m)*(b%m))%m := by rw [← Nat.pow_mod x r m]
    _ = _ := (Nat.mul_mod _ _ _).symm

theorem window_spec (radix a m fuel e : Nat) (pos : radix>0) (enough : e < radix^fuel) :
    expWindow radix a m fuel e = a^e % m := by
  induction fuel generalizing e with
  | zero => have ez : e=0 := by simpa using enough
            subst e
            rfl
  | succ n ih =>
    have half : e/radix < radix^n := (Nat.div_lt_iff_lt_mul pos).2 (by simpa [Nat.pow_succ] using enough)
    change forceNat (expWindow radix a m n (e / radix)) (fun x => (x^radix*a^(e%radix))%m) = _
    rw [forceNat_eq,ih _ half,reduced_power_mul,← Nat.pow_mul,← Nat.pow_add,Nat.div_add_mod']

def powers (k p : Nat) :=
  [2,3,5,7,11].all (fun a => expWindow (2^k) a p ((p-1).log2/k+1) (p-1) == 1)

theorem powers_eq (k : Nat) (hk : k>0) (p : Nat) : powers k p = binaryPowers p := by
  unfold powers binaryPowers
  apply congrArg (fun f : Nat → Bool => [2,3,5,7,11].all f)
  funext a
  rw [WitegPrimitive.expStep_eq, ← powMod, WitegSmallSieve.powMod_spec, window_spec]
  · exact Nat.pow_pos (by decide)
  · rw [← Nat.pow_mul]
    have enough : p-1 < 2^((p-1).log2+1) := by
      by_cases zero : p-1=0
      · simp [zero]
      · exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
    apply Nat.lt_of_lt_of_le enough
    apply Nat.pow_le_pow_right (by decide)
    have eq := Nat.mod_add_div (p-1).log2 k
    have lt := Nat.mod_lt (p-1).log2 hk
    rw [Nat.mul_add]
    omega

def permit (k w p : Nat) :=
  if [2,3,5,7,11].any (fun a => p%a == 0) then false else
    decide (2100 ≤ p ∧ p ≠ w) && [3,5,7,19].all (fun q => (p+1)%q != 0) && powers k p

theorem permit_eq (k : Nat) (hk : k>0) : permit k = WitegPrimitive.permit := by
  funext w p
  simp only [permit,powers_eq k hk,binaryPowers,WitegPrimitive.permit]

end Window
open WitegForest
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def gate (p : Nat) :=
  p%2!=0 && p%3!=0 && p%5!=0 && p%7!=0 &&
    (p+1)%3!=0 && (p+1)%5!=0 && (p+1)%7!=0

def mask := 12750362911881750600413245045650872120364550921628717940738

theorem concrete : (List.range 210).all (fun p => mask.testBit p == gate p) = true := by decide +kernel

theorem plus_congr (p r : Nat) (hr : r ∣ 210) : (p%210+1)%r=(p+1)%r := by
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hr,← Nat.add_mod]

theorem mask_eq (p : Nat) : mask.testBit (p%210) = gate p := by
  have mem : p%210 ∈ List.range 210 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have h := beq_iff_eq.mp (List.all_eq_true.mp concrete _ mem)
  rw [h]
  unfold gate
  simp only [Nat.mod_mod_of_dvd _ (show 2∣210 by decide), Nat.mod_mod_of_dvd _ (show 3∣210 by decide),
    Nat.mod_mod_of_dvd _ (show 5∣210 by decide), Nat.mod_mod_of_dvd _ (show 7∣210 by decide),
    plus_congr _ _ (show 3∣210 by decide),plus_congr _ _ (show 5∣210 by decide),plus_congr _ _ (show 7∣210 by decide)]

def permit (k w p : Nat) :=
  mask.testBit (p%210) && p%11!=0 && (p+1)%19!=0 &&
    decide (2100 ≤ p ∧ p≠w) && Window.powers k p

private theorem bools : ∀ a b c d e f g h i u v : Bool,
    (!a && !b && !c && !d && !f && !g && !h && !e && !i && u && v) =
      (if a || (b || (c || (d || e))) then false else u && (!f && (!g && (!h && !i))) && v) := by decide +kernel

theorem permit_eq (k : Nat) (hk : k>0) : permit k = WitegPrimitive.permit := by
  rw [←Window.permit_eq k hk]
  funext w p
  unfold permit Window.permit
  rw [mask_eq]
  simp only [gate,List.any_cons,List.all_cons,List.any_nil,List.all_nil,Bool.or_false,Bool.and_true]
  apply bools


#print axioms permit_eq
end WitegFastPermit
