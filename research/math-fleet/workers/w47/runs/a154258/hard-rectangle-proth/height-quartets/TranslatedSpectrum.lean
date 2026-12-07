import QuartetSpectrum
import IsolatedPattern

namespace SunA154258.QuartetSpectrum
open SunA154258.HardRectangle
open SunA154258.QuartetCore

private theorem fast_pair (j : ℕ) : fibPair j = (Nat.fib j, Nat.fib (j+1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change ((fibPair j).2, (fibPair j).1+(fibPair j).2) = _
    rw [ih]
    exact Prod.ext rfl Nat.fib_add_two.symm

private theorem fast_eq (j : ℕ) : fastFib j = Nat.fib j :=
  congrArg Prod.fst (fast_pair j)

/-- A specified triple is a witness in the index box for the original sequence. -/
def Represents (n K q s t : ℕ) : Prop :=
  q.Prime ∧ Odd q ∧ 2≤s ∧ 2≤t ∧ s≤K ∧ t≤K ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ q+Nat.fib s+Nat.fib t^2=n

private theorem represents_iff (n K q s t : ℕ) :
    Represents n K q s t ↔ Witness Nat.Prime n K q s t := by
  simp only [Represents, Witness, Shift, fast_eq, pow_two, Nat.add_assoc, Nat.odd_iff]

/-- Above any bound, the entire right-hand spectrum of a translated Fibonacci
square inside the index box consists precisely of the admissible Fibonacci
offsets.  The same translate also realizes the unique first triple at zero. -/
theorem translated_square_spectrum (r J B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ Odd p ∧
      (∀ j ≤ J, ∀ q s t : ℕ,
        Represents (p+(Nat.fib (r+5)^2+j)) (r+5) q s t ↔
        q=p ∧ t=r+5 ∧ 2≤s ∧ s≤r+5 ∧ j=Nat.fib s ∧
          (s%3≠0 ∨ (r+5)%3≠0)) ∧
      (∀ q s t : ℕ, Represents (p+Nat.fib (r+5)^2) (2*r+8) q s t ↔
        q=p ∧ s=2*r+8 ∧ t=r+3) := by
  let x := fastFib (r+5)*fastFib (r+5)
  let D := x+J+Shift (r+5) (r+5)+Shift (2*r+8) (2*r+8)
  obtain ⟨p,hB,hp,ho,_,hiso⟩ := A154258.Isolated.repeat_pattern D B
  have iso : Isolated Nat.Prime p D := hiso
  refine ⟨p,hB,hp,ho,?_,?_⟩
  · intro j hj q s t
    rw [represents_iff]
    have room : Shift (r+5) (r+5) ≤ D := by dsimp only [D]; omega
    have within : x+j≤D := by dsimp only [D]; omega
    simpa only [fast_eq,pow_two] using
      (@square_spectrum Nat.Prime r p D j q s t hp (Nat.odd_iff.mp ho) iso room within)
  · intro q s t
    rw [represents_iff]
    have room : Shift (2*r+8) (2*r+8) ≤ D := by dsimp only [D]; omega
    have within : x≤D := by dsimp only [D]; omega
    simpa only [fast_eq,pow_two] using
      (@first_spectrum Nat.Prime r p D q s t hp (Nat.odd_iff.mp ho) iso room within)

/-- Every index box recurs, with each admissible shift represented by the same
odd prime, and with every competing prime excluded. -/
theorem translated_index_box (k B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ Odd p ∧
      ∀ d ≤ Nat.fib k+Nat.fib k^2, ∀ q s t : ℕ,
        Represents (p+d) k q s t ↔ q=p ∧ 2≤s ∧ 2≤t ∧ s≤k ∧ t≤k ∧
          (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s+Nat.fib t^2=d := by
  let D := Nat.fib k+Nat.fib k^2
  obtain ⟨p,hB,hp,ho,_,hiso⟩ := A154258.Isolated.repeat_pattern D B
  refine ⟨p,hB,hp,ho,?_⟩
  intro d hd q s t
  constructor
  · rintro ⟨hq,_,hs,ht,hsk,htk,he,eq⟩
    have bound : Nat.fib s+Nat.fib t^2≤D :=
      Nat.add_le_add (Nat.fib_mono hsk) (Nat.pow_le_pow_left (Nat.fib_mono htk) 2)
    obtain ⟨qp,hit⟩ := hiso d _ q hd bound hq (by omega)
    exact ⟨qp,hs,ht,hsk,htk,he,hit⟩
  · rintro ⟨rfl,hs,ht,hsk,htk,he,hit⟩
    exact ⟨hp,ho,hs,ht,hsk,htk,he,by omega⟩

#print axioms translated_index_box

#print axioms translated_square_spectrum
end SunA154258.QuartetSpectrum
