module

prelude
public import CoreSmallTrial
public import FourteenSharpLower
import Init.RCases

@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
namespace A154258.ResidueCertificate.Core.LeastPeriodicLower

def base : Nat := 16573622288913674246456278427070920160125070354374881911709382198891293914658748895710113678530153448667501141437457906629268702039054873129996160421637989719782489116553081305467627793986782084499939526473796899141
def step : Nat := 19538876256359631153992448021949290033471773006698274201145749128221067529627209047036354604670424078567696463155551810749587258055886217895547843558118211268676593619581366330833587744670293482305112060980153233572426930112000
def palette (i : Fin 14) : Nat := #[3,5,7,11,13,17,19,23,29,59,61,89,449,521][i.val]!
private theorem step_spec : ∀ d : Fin 522, 0 < d.val → d.val ∣ step := by decide +kernel
private theorem palette_spec : ∀ i, 1 < palette i ∧ palette i ≤ 521 := by decide +kernel
private abbrev Trial (h q : Nat) := q ∣ base-h ∧
  ∀ d : Fin 522, 1<d.val → d.val ∣ base-h → q ≤ d.val
private theorem finite : ∀ s : Fin 27, ∀ t : Fin 15,
    2 ≤ s.val → 2 ≤ t.val → (fib s.val%2=1 ∨ fib t.val%2=1) →
    let h := fib s.val+fib t.val^2
    h≤142131 → h%2=0 → ∃ i, Trial h (palette i) := by decide +kernel

private theorem stable {k h : Nat} (size : 3 ≤ base+step*k-h) (low : h≤base)
    (i : Fin 14) (trial : Trial h (palette i)) :
    leastDivisor (base+step*k-h) = palette i := by
  let r := base+step*k-h
  have plus : r = (base-h)+step*k := by dsimp [r]; omega
  have stepDvd {d : Nat} (hdiv : d ∣ step) : d ∣ step*k := by
    obtain ⟨v,hv⟩ := hdiv
    exact ⟨v*k,by rw [hv,Nat.mul_assoc]⟩
  have ⟨big,small⟩ := palette_spec i
  have qdvd : palette i ∣ r := by
    rw [plus]
    exact Nat.dvd_add trial.1 (stepDvd (step_spec ⟨palette i,by omega⟩ (by omega)))
  have ⟨⟨pbig,pdvd⟩,least⟩ := leastDivisor_spec (show 1<r by dsimp [r]; omega)
  have upper := least _ big qdvd
  have remDvd := stepDvd (step_spec ⟨leastDivisor r,by omega⟩ (by omega))
  have diff := Nat.dvd_sub pdvd remDvd
  have back : r-step*k=base-h := by omega
  rw [back] at diff
  exact Nat.le_antisymm upper (trial.2 ⟨_,by omega⟩ pbig diff)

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
