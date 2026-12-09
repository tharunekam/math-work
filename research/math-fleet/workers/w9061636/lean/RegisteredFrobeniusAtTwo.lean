import CMLocalTrace
import FrobeniusQuotient
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open BealFiveThree BealFiveThree.FrobeniusQuotient

namespace BealCM

/-- The even-Y quotient Weil polynomial and a CM negative self-twist cannot
coexist. The output is the exact even-X divisibility needed by the registered
step, starting from its signed equation and mod-two clause. -/
theorem registered_two_from_quotient_and_CM {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    (p : ℕ) [CharP K p] (hp : 113≤p) (X Y Z : ℤ) (he : X^5+Y^3=Z^p)
    (hodd : Z%2=1) (F : U →ₗ[K] U) (A S T : Matrix (Fin 2) (Fin 2) K)
    (hdet : A.det=4) (hinv : T*S=1) (htwist : S*A*T= -A)
    (P : U →ₗ[K] (K×K)) (hsurj : Function.Surjective P)
    (hequiv : ∀ x, P (F x)=onPair (A 0 0) (A 0 1) (A 1 0) (A 1 1) (P x))
    (hweil : (2:ℤ)∣Y → ∀ x, quadratic F 1 4 (quadratic F 1 4 x)=0) : (2:ℤ)∣X := by
  have h₂ : (2:K)≠0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff K p 2).mp h
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have h₄ : (4:K)≠0 := by
    intro h
    have hd := (CharP.cast_eq_zero_iff K p 4).mp h
    have := Nat.le_of_dvd (by decide : 0<4) hd
    omega
  have hZ : Odd Z := ⟨Z/2,by omega⟩
  apply BealFiveThree.two_dvd_of_frobenius h₂ he hZ A S T hinv htwist
  intro hY
  have hdet' : A 0 0*A 1 1-A 0 1*A 1 0=4 := by simpa [Matrix.det_fin_two] using hdet
  have htrace := residual_trace F (A 0 0) (A 0 1) (A 1 0) (A 1 1) 1 P hsurj hequiv
    hdet' h₄ (hweil hY)
  simpa [Matrix.trace,Fin.sum_univ_two] using htrace

#print axioms registered_two_from_quotient_and_CM
end BealCM
