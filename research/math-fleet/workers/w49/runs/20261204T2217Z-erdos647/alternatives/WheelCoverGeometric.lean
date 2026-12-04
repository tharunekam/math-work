module

public import WheelCoverFast
import Mathlib.Tactic.Ring

/-! A periodic row with base mask b is b times a finite geometric sum.
The product and quotient below reduce by the kernel's literal Nat operations. -/

@[expose] public section

namespace W49.WheelCoverGeometric

open W49.WheelCover (rowBits tile shifts)

private theorem rowBits_lt (p inv : ℕ) (hp : 0 < p) (ks : List ℕ) :
    rowBits p inv ks < 2^p := by
  induction ks with
  | nil => exact Nat.two_pow_pos _
  | cons k ks ih =>
    simp only [rowBits]
    apply Nat.or_lt_two_pow ?_ ih
    split
    · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hp)
    · exact Nat.two_pow_pos _

private theorem span_sq (p h : ℕ) :
    (2 : ℕ)^(p*2^(h+1)) = 2^(p*2^h) * 2^(p*2^h) := by
  rw [show p*2^(h+1) = p*2^h + p*2^h by rw [pow_succ]; ring, pow_add]

private theorem pred_times_succ {v : ℕ} (hv : 0 < v) : (v-1)*(v+1) = v*v-1 := by
  cases v with
  | zero => omega
  | succ v =>
    simp only [Nat.succ_sub_one]
    have h : (v+1)*(v+1) = v*(v+1+1)+1 := by ring
    omega

private theorem packed_lt {t v : ℕ} (ht : t < v) : t*(v+1) < v*v := by
  calc
    t*(v+1) = t*v+t := by ring
    _ < t*v+v := Nat.add_lt_add_left ht _
    _ = (t+1)*v := by ring
    _ ≤ v*v := Nat.mul_le_mul_right _ ht

/-- The ordinary bit-doubling specification, with its geometric-series invariant. -/
private theorem tile_spec (p b h : ℕ) (hb : b < 2^p) :
    tile p b h < 2^(p*2^h) ∧
      tile p b h * (2^p-1) = b * (2^(p*2^h)-1) := by
  induction h with
  | zero => simpa only [tile, pow_zero, Nat.mul_one] using And.intro hb (rfl : b*(2^p-1) = _)
  | succ h ih =>
    let t := tile p b h
    let v := (2 : ℕ)^(p*2^h)
    have tlt : t < v := ih.1
    have step : tile p b (h+1) = t*(v+1) := by
      change t ||| (t <<< (p*2^h)) = _
      rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt tlt t, Nat.shiftLeft_eq]
      dsimp [v]
      ring
    rw [step, span_sq]
    change t*(v+1) < v*v ∧ t*(v+1)*(2^p-1) = b*(v*v-1)
    refine ⟨packed_lt tlt, ?_⟩
    calc
      t*(v+1)*(2^p-1) = (t*(2^p-1))*(v+1) := by ring
      _ = (b*(v-1))*(v+1) := by rw [show t*(2^p-1) = b*(v-1) from ih.2]
      _ = b*((v-1)*(v+1)) := by ring
      _ = b*(v*v-1) := by rw [pred_times_succ (show 0 < v from Nat.two_pow_pos _)]

def geometricPrimeMask (start width : ℕ) (r : ℕ × ℕ) : ℕ :=
  let p := r.1
  let h := (width/p+3).log2+1
  let b := rowBits p r.2 shifts
  (b*(2^(p*2^h)-1)/(2^p-1)) >>> (start%p)

def geometricUnionMask (start width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | r :: rs => geometricPrimeMask start width r ||| geometricUnionMask start width rs

theorem geometricPrimeMask_eq (start width : ℕ) (r : ℕ × ℕ) (hp : 0 < r.1) :
    geometricPrimeMask start width r = W49.WheelCoverFast.rawPrimeMask start width r := by
  have lt : (1 : ℕ) < 2^r.1 := by
    simpa only [pow_zero] using (Nat.pow_lt_pow_right (a := 2) (by decide) hp)
  have den : 0 < 2^r.1-1 := by omega
  let h := (width/r.1+3).log2+1
  let b := rowBits r.1 r.2 shifts
  have spec := (tile_spec r.1 b h (rowBits_lt r.1 r.2 hp shifts)).2
  have quotient : b*(2^(r.1*2^h)-1)/(2^r.1-1) = tile r.1 b h := by
    rw [← spec, Nat.mul_div_cancel _ den]
  exact congrArg (fun v : ℕ => v >>> (start % r.1)) quotient

theorem covered {start width : ℕ} (rs : List (ℕ × ℕ))
    (valid : ∀ r ∈ rs, W49.WheelCoverFast.Valid r) (large : 10000000000000 < 360360*start)
    (mask : geometricUnionMask start width rs % 2^width = 2^width-1) :
    ∀ i < width, ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  have eq (xs : List (ℕ × ℕ)) : (∀ r ∈ xs, W49.WheelCoverFast.Valid r) →
      geometricUnionMask start width xs = W49.WheelCoverFast.rawUnionMask start width xs := by
    induction xs with
    | nil => intro _; rfl
    | cons r xs ih =>
      intro valid'
      have hp := (valid' r List.mem_cons_self).1.pos
      have tail : ∀ r ∈ xs, W49.WheelCoverFast.Valid r :=
        fun a ha => valid' a (List.mem_cons_of_mem _ ha)
      simp only [geometricUnionMask, W49.WheelCoverFast.rawUnionMask,
        geometricPrimeMask_eq start width r hp, ih tail]
  exact W49.WheelCoverFast.covered rs valid large (by rwa [← eq rs valid])

#print axioms W49.WheelCoverGeometric.geometricPrimeMask_eq
#print axioms W49.WheelCoverGeometric.covered

end W49.WheelCoverGeometric
