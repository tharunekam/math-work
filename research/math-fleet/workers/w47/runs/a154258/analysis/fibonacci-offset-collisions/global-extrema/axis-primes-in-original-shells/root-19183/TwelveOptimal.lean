import TwelveRow00
import TwelveRow01
import TwelveRow02
import TwelveRow03
import TwelveRow04
import TwelveRow05
import TwelveRow06
import TwelveRow07
import TwelveRow08
import TwelveRow09
import TwelveRow10
import TwelveRow11
import ShellCoverColumns04
import ShellCoverColumns07
import ShellCoverColumns10
import ShellCoverColumns13
import ShellCoverColumns16
import ShellCoverColumns19
import ShellCoverColumns22
import ShellCoverColumns23
import TwelveAxis

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.TwelvePrimes

theorem membership {k : Fin 12} {p s t : ℕ} (hit : IsHit k p s t) : p∈primePool k := by
  fin_cases k
  · exact row0 hit
  · exact row1 hit
  · exact row2 hit
  · exact row3 hit
  · exact row4 hit
  · exact row5 hit
  · exact row6 hit
  · exact row7 hit
  · exact row8 hit
  · exact row9 hit
  · exact row10 hit
  · exact row11 hit

theorem necessarily_nonaxis {k : Fin 12} {p s t : ℕ} (hit : IsHit k p s t) :
    ¬ A154258.AxisObstruction.Axis (gap p) := by
  have mem := membership hit
  have clean := of_decide_eq_true (List.all_eq_true.mp (pools_exclude_axes k) p mem)
  obtain ⟨_,_,_,_,_,_,_,eqn⟩ := hit
  have h := target_bound k
  have cm : m^2 ≤ 400000000 := by decide +kernel
  have gb : gap p ≤ 400000000 := by unfold gap; omega
  intro axis
  have yes := all_axes_below gb axis
  rw [yes] at clean
  cases clean

theorem twelve_forced (p s t : Fin 12 → ℕ) (hit : ∀ k, IsHit k (p k) (s k) (t k)) :
    Function.Injective p ∧ ∀ k, ¬ A154258.AxisObstruction.Axis (gap (p k)) := by
  refine ⟨?_,fun k => necessarily_nonaxis (hit k)⟩
  intro i j eqn
  by_contra different
  have sep := of_decide_eq_true (List.all_eq_true.mp (separating_pools i j different) (p i) (membership (hit i)))
  exact sep (by simpa only [eqn] using membership (hit j))

theorem cover_by_twelve : IsCover designated := by
  intro i j hi hj par cap
  have budget : Nat.fib i+Nat.fib j^2 ≤ 38366 := by
    change 367987489 + Nat.fib i + Nat.fib j^2 < 368025856 at cap
    omega
  have ib : i < 24 := by
    by_contra! bad
    have a := Nat.fib_mono bad
    have v : Nat.fib 24=46368 := by decide +kernel
    omega
  have jb : j < 13 := by
    by_contra! bad
    have a := Nat.pow_le_pow_left (Nat.fib_mono bad) 2
    have v : Nat.fib 13^2=54289 := by decide +kernel
    omega
  by_cases eq2 : i=2
  · subst i
    exact coverColumn2 j hj jb par cap
  by_cases eq3 : i=3
  · subst i
    exact coverColumn3 j hj jb par cap
  by_cases eq4 : i=4
  · subst i
    exact coverColumn4 j hj jb par cap
  by_cases eq5 : i=5
  · subst i
    exact coverColumn5 j hj jb par cap
  by_cases eq6 : i=6
  · subst i
    exact coverColumn6 j hj jb par cap
  by_cases eq7 : i=7
  · subst i
    exact coverColumn7 j hj jb par cap
  by_cases eq8 : i=8
  · subst i
    exact coverColumn8 j hj jb par cap
  by_cases eq9 : i=9
  · subst i
    exact coverColumn9 j hj jb par cap
  by_cases eq10 : i=10
  · subst i
    exact coverColumn10 j hj jb par cap
  by_cases eq11 : i=11
  · subst i
    exact coverColumn11 j hj jb par cap
  by_cases eq12 : i=12
  · subst i
    exact coverColumn12 j hj jb par cap
  by_cases eq13 : i=13
  · subst i
    exact coverColumn13 j hj jb par cap
  by_cases eq14 : i=14
  · subst i
    exact coverColumn14 j hj jb par cap
  by_cases eq15 : i=15
  · subst i
    exact coverColumn15 j hj jb par cap
  by_cases eq16 : i=16
  · subst i
    exact coverColumn16 j hj jb par cap
  by_cases eq17 : i=17
  · subst i
    exact coverColumn17 j hj jb par cap
  by_cases eq18 : i=18
  · subst i
    exact coverColumn18 j hj jb par cap
  by_cases eq19 : i=19
  · subst i
    exact coverColumn19 j hj jb par cap
  by_cases eq20 : i=20
  · subst i
    exact coverColumn20 j hj jb par cap
  by_cases eq21 : i=21
  · subst i
    exact coverColumn21 j hj jb par cap
  by_cases eq22 : i=22
  · subst i
    exact coverColumn22 j hj jb par cap
  by_cases eq23 : i=23
  · subst i
    exact coverColumn23 j hj jb par cap
  omega

theorem lower_bound (budget : Finset ℕ) (cover : IsCover budget) : 12 ≤ budget.card := by
  classical
  have all : ∀ k : Fin 12, ∃ p s t : ℕ, IsHit k p s t ∧ p∈budget := by
    intro k
    obtain ⟨hi,hj,par,eqn,_large,cap⟩ := all_original_inputs.2 k
    have cap' : m^2+Nat.fib (ordinary k)+Nat.fib (squared k)^2 < (m+1)^2 := by
      rw [← eqn]
      exact cap
    obtain ⟨p,s,t,h,whereIs⟩ := cover (ordinary k) (squared k) hi hj par cap'
    have actual : IsHit k p s t := by
      change AtHit (target k) p s t
      rw [eqn]
      exact h
    exact ⟨p,s,t,actual,whereIs.resolve_left (necessarily_nonaxis actual)⟩
  choose p s t hit inside using all
  have injective := (twelve_forced p s t hit).1
  let f : Fin 12 → ↥budget := fun k => ⟨p k,inside k⟩
  have inj : Function.Injective f := by
    intro i j e
    apply injective
    exact congrArg (fun z : ↥budget => z.val) e
  have card := Fintype.card_le_of_injective f inj
  simpa using card

theorem exact_minimum_nonaxis_prime_budget :
    IsCover designated ∧ designated.card=12 ∧ ∀ budget : Finset ℕ, IsCover budget → 12 ≤ budget.card :=
  ⟨cover_by_twelve,designated_card,lower_bound⟩

#print axioms twelve_forced
#print axioms cover_by_twelve
#print axioms lower_bound
#print axioms exact_minimum_nonaxis_prime_budget
end A154258.TwelvePrimes
