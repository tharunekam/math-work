module

prelude
public import LeastPeriodicStep
public import LeastPeriodicSmooth
public import LeastPeriodicFinite
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

private theorem stable {k h : Nat} (size : 3 ≤ base+step*k-h) (low : h≤base)
    (i : Fin 14) (trial : Trial h i) :
    leastDivisor (base+step*k-h) = palette i := by
  let r := base+step*k-h
  have plus : r = (base-h)+step*k := by dsimp [r]; omega
  have stepDvd {d : Nat} (hdiv : d ∣ step) : d ∣ step*k := by
    obtain ⟨v,hv⟩ := hdiv
    exact ⟨v*k,by rw [hv,Nat.mul_assoc]⟩
  have ⟨big,small⟩ := palette_spec i
  have qdvd : palette i ∣ r := by
    rw [plus]
    exact Nat.dvd_add trial.1 (stepDvd (step_spec ⟨palette i,by omega⟩ (show 0 < palette i by omega)))
  have ⟨⟨pbig,pdvd⟩,least⟩ := leastDivisor_spec (show 1<r by dsimp [r]; omega)
  have upper := least _ big qdvd
  have remDvd := stepDvd (step_spec ⟨leastDivisor r,by omega⟩ (show 0 < leastDivisor r by omega))
  have diff := Nat.dvd_sub pdvd remDvd
  have back : r-step*k=base-h := by omega
  rw [back] at diff
  apply Nat.le_antisymm upper
  apply Nat.le_of_not_gt
  intro tooSmall
  have ins := smooth_spec i ⟨leastDivisor r,by omega⟩ (show 0 < leastDivisor r by omega) tooSmall
  have cop := Nat.dvd_gcd diff ins
  rw [trial.2] at cop
  have eq := Nat.eq_one_of_dvd_one cop
  omega

theorem no_fifteen_on_progression (k : Nat) :
    ¬HasDistinctLeast 15 (base+step*k) 142131 := by
  rintro ⟨w,good,different⟩
  have hit (i : Fin 15) : ∃ j : Fin 14, leastDivisor (base+step*k-w i)=palette j := by
    obtain ⟨e,b,sz,od⟩ := good i
    obtain ⟨s,t,hs,ht,par,eq⟩ := FourteenLower.bounded_indices (by omega) e
    have parity : w i%2=0 := by unfold base step at od sz; omega
    obtain ⟨j,trial⟩ := finite s t hs ht par (eq.symm ▸ b) (eq.symm ▸ parity)
    rw [eq] at trial
    exact ⟨j,stable sz (by unfold base; omega) j trial⟩
  let color (i : Fin 15) := Classical.choose (hit i)
  have eq (i : Fin 15) := Classical.choose_spec (hit i)
  have inj (i j : Fin 15) (same : color i=color j) : i=j :=
    different i j ((eq i).trans ((congrArg palette same).trans (eq j).symm))
  have impossible := fin_width color inj
  omega

#print axioms no_fifteen_on_progression
end A154258.ResidueCertificate.Core.LeastPeriodicLower
