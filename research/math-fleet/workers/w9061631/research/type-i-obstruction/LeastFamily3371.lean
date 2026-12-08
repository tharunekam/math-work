import FiniteFamilyObstruction
import TypeI3371

/-! Exact minimality of the first Type-I parameter product for the explicit
419-digit masked prime. The cofactor test enumerates only the positive
integers of the required residue in the finite divisor interval. -/

namespace SierpinskiMinimal3371

open SierpinskiFiniteFamilyObstruction SierpinskiTypeI3371

private def productTest (p t : ℕ) : Bool :=
  if p % (5*t) = 1 then true else
    (List.range (t+1)).all fun a =>
      if a=0 ∨ t%a≠0 then true else
        (List.range (a+2)).all fun i => decide (¬ (5*t*i-p%(5*t)) ∣ 5*a*t+1)

private theorem test_excludes {p a d f : ℕ} (ha : 0<a) (hd : 0<d)
    (hfac : f ∣ 5*a^2*d+1) (hfit : 5*a*d ∣ p+f)
    (checked : productTest p (a*d) = true) : False := by
  let t := a*d
  let m := 5*t
  have ht : 1≤t := Nat.mul_pos ha hd
  have hm : 5≤m := by dsimp [m]; omega
  have fit : m ∣ p+f := by simpa only [m,t,Nat.mul_assoc] using hfit
  by_cases one : p%m=1
  · have eqn : p ≡ 1 [MOD m] := by
      change p%m=1%m
      simpa only [Nat.mod_eq_of_lt (show 1<m by omega)] using one
    have added : (p+f)%m=(1+f)%m := Nat.ModEq.add_right f eqn
    have v : m ∣ 1+f := Nat.dvd_of_mod_eq_zero (added.symm.trans (Nat.mod_eq_zero_of_dvd fit))
    exact cannot_fit_one ha hd hfac (by simpa only [m,t,Nat.mul_assoc] using v)
  change (if p%m=1 then true else (List.range (t+1)).all _) = true at checked
  rw [if_neg one] at checked
  have haT : a≤t := by simpa only [t,Nat.mul_one] using Nat.mul_le_mul_left a (show 1≤d by omega)
  have hcheck := List.all_eq_true.mp checked a (List.mem_range.mpr (by omega))
  have hmod : t%a=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right a d)
  have htest : ¬ (a=0 ∨ t%a≠0) := by omega
  rw [if_neg htest] at hcheck
  let r := p%m
  have divr : m ∣ r+f := by
    have sum := Nat.mod_add_div p m
    have he : p+f=(r+f)+m*(p/m) := by dsimp [r]; omega
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right m (p/m))).mpr
    rwa [← he]
  obtain ⟨i,hi⟩ := divr
  have maxF : f ≤ a*m+1 := calc
    f ≤ 5*a^2*d+1 := Nat.le_of_dvd (by positivity) hfac
    _ = a*m+1 := by dsimp [m,t]; ring
  have rsmall : r<m := Nat.mod_lt p (by omega)
  have iBound : i<a+2 := by
    by_contra! big
    have mult := Nat.mul_le_mul_left m big
    nlinarith only [hm,hi,maxF,rsmall,mult]
  have hit := List.all_eq_true.mp hcheck i (List.mem_range.mpr iBound)
  have bad : ¬ (m*i-r) ∣ 5*a*t+1 := of_decide_eq_true hit
  have key : m*i-r=f := by omega
  rw [key] at bad
  exact bad (by simpa only [t,Nat.pow_two,Nat.mul_assoc] using hfac)

private def part (b : ℕ) : Bool :=
  (List.range 100).all fun i =>
    let t := 100*b+i
    if t=0 ∨ 3371≤t then true else productTest sample t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified0 : part 0 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified1 : part 1 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified2 : part 2 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified3 : part 3 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified4 : part 4 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified5 : part 5 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified6 : part 6 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified7 : part 7 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified8 : part 8 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified9 : part 9 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified10 : part 10 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified11 : part 11 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified12 : part 12 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified13 : part 13 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified14 : part 14 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified15 : part 15 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified16 : part 16 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified17 : part 17 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified18 : part 18 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified19 : part 19 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified20 : part 20 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified21 : part 21 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified22 : part 22 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified23 : part 23 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified24 : part 24 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified25 : part 25 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified26 : part 26 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified27 : part 27 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified28 : part 28 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified29 : part 29 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified30 : part 30 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified31 : part 31 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified32 : part 32 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem verified33 : part 33 = true := by decide +kernel

private theorem all_parts (b : ℕ) (hb : b<34) : part b=true := by
  interval_cases b
  · exact verified0
  · exact verified1
  · exact verified2
  · exact verified3
  · exact verified4
  · exact verified5
  · exact verified6
  · exact verified7
  · exact verified8
  · exact verified9
  · exact verified10
  · exact verified11
  · exact verified12
  · exact verified13
  · exact verified14
  · exact verified15
  · exact verified16
  · exact verified17
  · exact verified18
  · exact verified19
  · exact verified20
  · exact verified21
  · exact verified22
  · exact verified23
  · exact verified24
  · exact verified25
  · exact verified26
  · exact verified27
  · exact verified28
  · exact verified29
  · exact verified30
  · exact verified31
  · exact verified32
  · exact verified33

theorem every_witness_product {a d f : ℕ} (ha : 0<a) (hd : 0<d)
    (hfac : f ∣ 5*a^2*d+1) (hfit : 5*a*d ∣ sample+f) : 3371≤a*d := by
  by_contra! small
  let t := a*d
  have hpos : 0<t := Nat.mul_pos ha hd
  have hsmall : t<3371 := small
  have h := all_parts (t/100) (by omega)
  have rem := List.all_eq_true.mp h (t%100) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have e : 100*(t/100)+t%100=t := by omega
  have g : ¬ (t=0 ∨ 3371≤t) := by omega
  change (if 100*(t/100)+t%100=0 ∨ 3371≤100*(t/100)+t%100 then true else
    productTest sample (100*(t/100)+t%100))=true at rem
  rw [e, if_neg g] at rem
  exact test_excludes ha hd hfac hfit rem

theorem attained_minimum :
    (103494 ∣ 5*3371^2*1+1) ∧ (5*3371*1 ∣ sample+103494) ∧
    ∀ a d f : ℕ, 0<a → 0<d → f ∣ 5*a^2*d+1 → 5*a*d ∣ sample+f → 3371≤a*d := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  exact fun _ _ _ ha hd fac fit => every_witness_product ha hd fac fit

end SierpinskiMinimal3371
