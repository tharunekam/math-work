import Repeated41Tail1913Primes
import Repeated41Tail1913Classes

namespace Repeated41TailNext9570
open Repeated41TailRows Repeated41Tail1913Lucas Repeated41Tail1913Certificates
open Repeated41Tail1913Structure

private theorem certifyBits (bits p a : Nat) (fs : List (Nat × Nat)) (hp : 1 < p) (bound : p < 2^bits)
    (factored : factorProduct fs = p-1) (ret : powLoop p a bits (p-1) = 1)
    (known : ∀ f ∈ fs, ByDivisors f.1)
    (proper : fs.all (fun f => decide (powLoop p a bits ((p-1)/f.1) ≠ 1)) = true) : ByDivisors p := by
  have small : p-1 < 2^bits := Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound
  apply scalarLucas p a hp ((powLoop_correct p a bits (p-1) small).symm.trans ret)
  intro q prime divides
  obtain ⟨f, hf, eq⟩ := factorMember naturalFactorRules prime fs known (factored.symm ▸ divides)
  have neq := of_decide_eq_true ((List.all_eq_true.mp proper) f hf)
  have hdiv : (p-1)/f.1 < 2^bits := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small
  rw [powLoop_correct _ _ _ _ hdiv,eq] at neq
  exact neq


private theorem cert239 : ByDivisors 239 :=
  certifyBits 8 239 7 [(2, 1), (7, 1), (17, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons cert2 (knownCons cert7 (knownCons cert17 knownNil))) (by rfl)

private theorem cert1913 : ByDivisors 1913 :=
  certifyBits 11 1913 3 [(2, 3), (239, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons cert2 (knownCons cert239 knownNil)) (by rfl)

private theorem cert937 : ByDivisors 937 :=
  certifyBits 10 937 5 [(2, 3), (3, 2), (13, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons cert2 (knownCons cert3 (knownCons cert13 knownNil))) (by rfl)

private theorem cert1094417 : ByDivisors 1094417 :=
  certifyBits 21 1094417 3 [(2, 4), (73, 1), (937, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons cert2 (knownCons cert73 (knownCons cert937 knownNil))) (by rfl)

private theorem cert1591150987961 : ByDivisors 1591150987961 :=
  certifyBits 41 1591150987961 3 [(2, 3), (5, 1), (19, 1), (1913, 1), (1094417, 1)] (by decide) (by decide) (by rfl) (by rfl)
    (knownCons cert2 (knownCons cert5 (knownCons cert19 (knownCons cert1913 (knownCons cert1094417 knownNil))))) (by rfl)


/-- The first surviving half-exponent has an ordinary prime supplying three twice. -/
theorem exclude1913 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary) : ¬1913 ∣ u := by
  apply collision_excludes L (q:=1591150987961)
  · exact ⟨cert1591150987961, by decide⟩
  · set_option exponentiation.threshold 2000 in decide +kernel
  · exact Or.inl (by decide)

/-- The four other admissible indices up to 1930 have a small divisor. -/
private theorem interval : ∀ i : Fin 18, let d := 1913 + i.val
    d%8=1 ∨ d%8=3 → d=1913 ∨ 3∣d ∨ 5∣d ∨ 17∣d := by decide +kernel

theorem raise_to_1931 {u : Nat} {ordinary : Nat → Prop} (L : Laws u ordinary)
    (prior : ∀ d, d∣u → 2≤d → 1913≤d)
    (classes : ∀ d, d∣u → d%8=1 ∨ d%8=3) :
    ∀ d, d∣u → 2≤d → 1931≤d := by
  intro d hd h2
  have lower := prior d hd h2
  by_cases high : 1931≤d
  · exact high
  · let i : Fin 18 := ⟨d-1913, by omega⟩
    have hc := interval i
    have he : 1913+i.val=d := by dsimp [i]; omega
    dsimp only at hc
    rw [he] at hc
    rcases hc (classes d hd) with eq | f | f | f
    · exact False.elim (exclude1913 L (eq ▸ hd))
    · have := prior 3 (Nat.dvd_trans f hd) (by decide)
      omega
    · have := prior 5 (Nat.dvd_trans f hd) (by decide)
      omega
    · have := prior 17 (Nat.dvd_trans f hd) (by decide)
      omega

end Repeated41TailNext9570
#print axioms Repeated41TailNext9570.raise_to_1931
