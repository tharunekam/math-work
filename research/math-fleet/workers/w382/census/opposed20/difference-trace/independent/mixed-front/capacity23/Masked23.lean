import PhysicalMaskedDecision

namespace Erdos142Interval90.Masked23
open FourTermInterval FourTermInterval.Extrema FourTermInterval.GroupedMask
open FourTermInterval.AvailabilityCatalogue

def Supported (s : Nat → Bool) (start mask : Nat) : Prop :=
  ∀ i < 23, s (start+i) = true → mask.testBit i = true

def base (parts : List (List Nat)) (start target mask : Nat) : Bool :=
  parts.any fun p => decide (p.sum = 23) && p.all (fun n => decide (n ≤ 20)) &&
    decide (cost FourTermInterval.MaskCapacity.Table20.cap (mask <<< start) start p ≤ target)

theorem base_sound (parts : List (List Nat)) {s : Nat → Bool} (free : Free s 90)
    {start target mask : Nat} (room : start+23 ≤ 90) (support : Supported s start mask)
    (ok : base parts start target mask = true) : count s start 23 ≤ target := by
  obtain ⟨p,_,valid⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at valid
  have small (n : Nat) (member : n ∈ p) : n ≤ 20 :=
    of_decide_eq_true (List.all_eq_true.mp valid.1.2 n member)
  have bound := partition_upper (word := mask <<< start) FourTermInterval.MaskCapacity.Table20.upper
    free p start small (by omega) (fun i lower upper chosen => by
      have same : start+(i-start)=i := by omega
      have hit := support (i-start) (by omega) (by simpa only [same] using chosen)
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨lower,hit⟩)
  rw [valid.1.1] at bound
  exact Nat.le_trans bound valid.2

def check (leaf : Nat → Bool) (options : Nat → List (Nat × Nat)) : Nat → Nat → Bool
  | 0, mask => leaf mask
  | fuel+1, mask => leaf mask || (options mask).any (fun r =>
      let a := r.1
      let d := r.2
      decide (0 < d ∧ a+3*d < 23) &&
        check leaf options fuel (mask ^^^ 2^a) &&
        check leaf options fuel (mask ^^^ 2^(a+d)) &&
        check leaf options fuel (mask ^^^ 2^(a+2*d)) &&
        check leaf options fuel (mask ^^^ 2^(a+3*d)))

private theorem drop {s : Nat → Bool} {start mask j : Nat} (support : Supported s start mask)
    (off : s (start+j) = false) : Supported s start (mask ^^^ 2^j) := by
  intro i within on
  have ne : j≠i := by
    intro eq
    subst i
    exact Bool.noConfusion (on.symm.trans off)
  rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne ne,support i within on]
  decide

theorem sound {s : Nat → Bool} (free : Free s 90) {start target : Nat} (room : start+23 ≤ 90)
    (leaf : Nat → Bool) (options : Nat → List (Nat × Nat))
    (basis : ∀ m, Supported s start m → leaf m = true → count s start 23 ≤ target)
    (fuel m : Nat) (support : Supported s start m) (ok : check leaf options fuel m = true) :
    count s start 23 ≤ target := by
  induction fuel generalizing m with
  | zero => exact basis m support ok
  | succ fuel ih =>
    rcases Bool.or_eq_true.mp ok with h | rec
    · exact basis m support h
    obtain ⟨⟨a,d⟩,_,hit⟩ := List.any_eq_true.mp rec
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hit
    obtain ⟨⟨⟨⟨valid,x0⟩,x1⟩,x2⟩,x3⟩ := hit
    have localFree : Free (fun n => s (start+n)) 23 := free_translate free room
    by_cases h0 : s (start+a) = true
    · by_cases h1 : s (start+(a+d)) = true
      · by_cases h2 : s (start+(a+2*d)) = true
        · exact ih _ (drop support (Bool.eq_false_iff.mpr (localFree a d valid.1 valid.2 h0 h1 h2))) x3
        · exact ih _ (drop support (Bool.eq_false_iff.mpr h2)) x2
      · exact ih _ (drop support (Bool.eq_false_iff.mpr h1)) x1
    · exact ih _ (drop support (Bool.eq_false_iff.mpr h0)) x0

theorem partition_omission {s : Nat → Bool} (free : Free s 90) {start mask target : Nat}
    (room : start+23 ≤ 90) (support : Supported s start mask) (parts : List (List Nat))
    (options : Nat → List (Nat × Nat))
    (ok : check (base parts start target) options 4 mask = true) : count s start 23 ≤ target :=
  sound free room (base parts start target) options (fun _ h b => base_sound parts free room h b)
    4 mask support ok

#print axioms partition_omission
end Erdos142Interval90.Masked23
