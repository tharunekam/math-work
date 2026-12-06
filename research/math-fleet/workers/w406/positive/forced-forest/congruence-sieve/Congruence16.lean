import Mathlib

/-! A certified residue sieve for the zero-three special congruence in
TheBarLab's finite Erdős 1052 recurrence. Bit i records the odd residue
2i+1 modulo 16. Each packed word translates an entire four-bit subset
through multiplication by the specified residue. -/

namespace MathFleet.W406.Congruence16

private def residue (x : ℕ) : Fin 16 := ⟨x%16,Nat.mod_lt _ (by decide)⟩
private def seen (s : Fin 256) (r : Fin 16) := s.val.testBit (r.val/2)

private def translated (r : ℕ) : ℕ × ℕ :=
  match r with
  | 1 => (0xf0e0d0c0b0a09080706050403020100,0xf0e0d0c0b0a090807060504030201000)
  | 3 => (0x96948684161406049290828012100200,0x69496848614160402909280821012000)
  | 5 => (0x96921612868206029490141084800400,0x69296121682860204909410148084000)
  | 7 => (0xf070b030d0509010e060a020c040800,0xf070b030d0509010e060a020c0408000)
  | 9 => (0xf0e0d0c0b0a090807060504030201000,0xf0e0d0c0b0a09080706050403020100)
  | 11 => (0x69496848614160402909280821012000,0x96948684161406049290828012100200)
  | 13 => (0x69296121682860204909410148084000,0x96921612868206029490141084800400)
  | 15 => (0xf070b030d0509010e060a020c0408000,0xf070b030d0509010e060a020c040800)
  | _ => (0,0)

private def extend (r : Fin 16) (s : Fin 256) : Fin 256 :=
  let (lo,hi) := translated r.val
  let image := (lo >>> (8*(s.val%16))) ||| (hi >>> (8*(s.val/16)))
  ⟨(s.val ||| image)%256,Nat.mod_lt _ (by decide)⟩

private def mask : List ℕ → Fin 256
  | [] => 1
  | f::xs => extend (residue f) (mask xs)

def avoids (xs : List ℕ) := !(seen (mask xs) 11)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private noncomputable def keepCheck :
    PLift (∀ (r : Fin 16) (s : Fin 256) (t : Fin 16),
      seen s t = true → seen (extend r s) t = true) := ⟨by intro r; fin_cases r <;> decide +kernel⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private noncomputable def mulCheck :
    PLift (∀ (r : Fin 16) (s : Fin 256) (t : Fin 16),
      r.val%2 = 1 → t.val%2 = 1 → seen s t = true →
      seen (extend r s) (r*t) = true) := ⟨by intro r; fin_cases r <;> decide +kernel⟩

private theorem residue_mul (a b : ℕ) : residue (a*b) = residue a * residue b :=
  Fin.ext (Nat.mul_mod a b 16)

private theorem mask_sound : ∀ {xs : List ℕ} {U : Finset ℕ}, U ⊆ xs.toFinset →
    (∏ f∈U,f)%2 = 1 → seen (mask xs) (residue (∏ f∈U,f)) = true
  | [], U, h, _ => by
    have empty : U = ∅ := Finset.subset_empty.mp h
    subst U
    decide +kernel
  | f :: xs, U, h, odd => by
    have smaller : U.erase f ⊆ xs.toFinset := by
      intro x hx
      have we := Finset.mem_erase.mp hx
      simpa [we.1] using h we.2
    by_cases hf : f ∈ U
    · let p := ∏ x∈U.erase f,x
      have prod : (∏ x∈U,x) = f*p := (Finset.mul_prod_erase U f hf).symm
      rw [prod] at odd ⊢
      have fo : f%2 = 1 := by
        by_contra hn
        have hz : f%2 = 0 := by omega
        rw [Nat.mul_mod,hz,zero_mul] at odd
        contradiction
      have po : p%2 = 1 := by
        by_contra hn
        have hz : p%2 = 0 := by omega
        rw [Nat.mul_mod,hz,mul_zero] at odd
        contradiction
      rw [residue_mul]
      apply mulCheck.down
      · change (f%16)%2 = 1
        omega
      · change (p%16)%2 = 1
        omega
      · exact mask_sound smaller po
    · rw [Finset.erase_eq_of_notMem hf] at smaller
      exact keepCheck.down (residue f) (mask xs) _ (mask_sound smaller odd)

theorem sound {xs : List ℕ} {U : Finset ℕ} (ok : avoids xs = true)
    (sub : U ⊆ xs.toFinset) : (6*(∏ f∈U,f)-1)%2097152 ≠ 1 := by
  intro hm
  let p := ∏ f∈U,f
  have mod16 : p%16 = 11 := by dsimp [p]; omega
  have odd : p%2 = 1 := by omega
  have h := mask_sound sub odd
  have hit : residue p = 11 := Fin.ext mod16
  change seen (mask xs) (residue p) = true at h
  rw [hit] at h
  simp [avoids,h] at ok

end MathFleet.W406.Congruence16
