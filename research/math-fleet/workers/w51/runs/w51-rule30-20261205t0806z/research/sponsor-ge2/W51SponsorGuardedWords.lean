import W51SponsorGapCoding
import W51FinitePopulation

/-! An explicit binary family inside both finite-gap refinements that
stays aperiodic and requires infinite initial support. The inverse
finite row uses the sponsor's executable triangular reconstruction. -/
namespace W51.SponsorGuardedWords

open Ruliology.CellularAutomata W51.SponsorGapCore
open Rule30PeriodTwoWidth13 (tr wtH iter_agree)
open Rule30PeriodTwoQuintupleExclusions (packTrace testBit_packTrace seedOfTrace seedOfTrace_eq)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords)
open Rule30PeriodTwoPure35Exclusions (GE2Pure35Refined)

theorem packed_congr (H : Nat) (b c : Nat → Bool) (eq : ∀ t, t<H → b t=c t) :
    packTrace H b=packTrace H c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_packTrace,testBit_packTrace]
  by_cases small : i<H
  · rw [eq i small]
  · simp [small]

theorem forward (H : Nat) (b : Nat → Bool) :
    let y := seedOfTrace H (packTrace H b)
    y<2^H ∧ ∀ t, t<H → tr y t=b t := by
  obtain ⟨y,small,agrees⟩ := realizes b H
  have eq := packed_congr H (tr y) b agrees
  dsimp only
  rw [←eq,seedOfTrace_eq small]
  exact ⟨small,agrees⟩

theorem inverse (H x : Nat) (within : x<2^H) :
    packTrace H (tr (seedOfTrace H x))=x := by
  have bits : packTrace H x.testBit=x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_packTrace]
    by_cases small : i<H
    · simp [small]
    · have le : 2^H≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
      simp [small,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le within le)]
  obtain ⟨_,agrees⟩ := forward H x.testBit
  rw [bits] at agrees
  exact (packed_congr H _ _ agrees).trans bits

def selector (a : Nat → Bool) (j : Nat) :=
  if j%3=0 then !tr (j/3) (36*j+6)
  else if j%3=1 then sparse (j/3) else a (j/3)

def coded (a : Nat → Bool) := wall (selector a)

theorem readable (a : Nat → Bool) (j : Nat) : coded a (108*j+78)=a j := by
  rw [show 108*j+78=36*(3*j+2)+6 by omega,coded,decode]
  simp [selector,show (3*j+2)%3=2 by omega,show (3*j+2)/3=j by omega]

theorem family_injective (a b : Nat → Bool) (same : coded a=coded b) : a=b := by
  funext j
  simpa only [readable] using congrFun same (108*j+78)

theorem differs (a : Nat → Bool) (y : Nat) : coded a (108*y+6)≠tr y (108*y+6) := by
  rw [show 108*y+6=36*(3*y)+6 by omega,coded,decode]
  unfold selector
  rw [show 3*y%3=0 by omega,if_pos rfl,show 3*y/3=y by omega]
  cases tr y (36*(3*y)+6) <;> decide

private theorem marker (a : Nat → Bool) (j : Nat) : selector a (3*j+1)=sparse j := by
  simp [selector,show (3*j+1)%3=1 by omega,show (3*j+1)/3=j by omega]

theorem no_clock (a : Nat → Bool) (T P : Nat) (pos : 0<P) :
    ¬∀ t, T≤t → coded a (t+P)=coded a t := by
  intro clock
  have sel := periodicity_reflects (selector a) T P clock
  have part (j : Nat) (late : T≤j) : sparse (j+P)=sparse j := by
    have w := (sel (3*j+1+P+P) (by omega)).trans
      ((sel (3*j+1+P) (by omega)).trans (sel (3*j+1) (by omega)))
    rwa [show 3*j+1+P+P+P=3*(j+P)+1 by omega,marker,marker] at w
  apply aperiodic (36*T) (36*P) (by omega)
  intro t late
  unfold wall
  rw [show (t+36*P)/36=t/36+P by omega,show (t+36*P)%36=t%36 by omega,part _ (by omega)]

theorem admitted (a : Nat → Bool) (m : Nat) : GE2ThirtyWords (coded a) m ∧ GE2Pure35Refined (coded a) m :=
  W51.SponsorGapCoding.both (selector a) m

def finiteRow (a : Nat → Bool) (m : Nat) :=
  seedOfTrace (2*m) (packTrace (2*m) (coded a))

theorem finite_row (a : Nat → Bool) (m : Nat) :
    finiteRow a m<2^(2*m) ∧ (∀ t, t<2*m → tr (finiteRow a m) t=coded a t) ∧
      GE2ThirtyWords (tr (finiteRow a m)) m ∧ GE2Pure35Refined (tr (finiteRow a m)) m := by
  obtain ⟨y,small,agrees,both⟩ := W51.SponsorGapCoding.finite_seed (selector a) m
  have eq := packed_congr (2*m) (tr y) (coded a) agrees
  unfold finiteRow
  rw [←eq,seedOfTrace_eq small]
  exact ⟨small,agrees,both⟩

theorem minimum_seed (a : Nat → Bool) (m y : Nat) (agrees : ∀ t, t<2*m → tr y t=coded a t) :
    2*m≤108*y+6 := by
  by_cases yes : 2*m≤108*y+6
  · exact yes
  · exact ((differs a y) (agrees _ (by omega)).symm).elim

def horizon (A : Nat) := W51.FinitePopulation.deadline (fun y => 54*y+4) A

theorem population (a : Nat → Bool) (A y : Nat)
    (agrees : ∀ t, t<2*horizon A → tr y t=coded a t) : A<wtH (2*horizon A) y := by
  let p (z m : Nat) := ∀ t, t<2*m → tr z t=coded a t
  let w (z h : Nat) := wtH h z
  have counts : W51.FinitePopulation.Counts w := by
    constructor
    · intro z; rfl
    · intro z h
      change wtH h z+(if z.testBit h=true then 1 else 0)=wtH h z+(z.testBit h).toNat
      cases z.testBit h <;> rfl
  have closed : W51.FinitePopulation.Closed p := by
    intro z i j le valid t ht
    exact valid t (by omega)
  have local_prefix : W51.FinitePopulation.Local p := by
    intro z u m same valid t ht
    exact (iter_agree t (2*m) same 0 (by omega)).symm.trans (valid t ht)
  have fails (z : Nat) : ¬p z (54*z+4) := by
    intro agree
    have bound := minimum_seed a (54*z+4) z agree
    omega
  exact W51.FinitePopulation.uniform counts closed local_prefix (fun z => 54*z+4) fails A y agrees

#print axioms forward
#print axioms inverse
#print axioms readable
#print axioms family_injective
#print axioms differs
#print axioms no_clock
#print axioms admitted
#print axioms finite_row
#print axioms minimum_seed
#print axioms population
end W51.SponsorGuardedWords
