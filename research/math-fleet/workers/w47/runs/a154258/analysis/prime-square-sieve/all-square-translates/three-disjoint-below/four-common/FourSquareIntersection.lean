import PatternReduction
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace A154258.FourSquareIntersection
open A154258.ShiftDifference A154258.CommonPattern

def delta (j : Fin 4) : ℕ :=
  match j.val with
  | 0 => 0
  | 1 => 1
  | 2 => 9
  | _ => 25

private instance (s t : ℕ) : Decidable (Eligible s t) := by
  unfold Eligible
  infer_instance

def Realizes (h : ℕ) : Prop :=
  ∀ j : Fin 4, ∃ s t, Eligible s t ∧ shift s t = h + delta j

private def extended (k : ℕ) : Prop := k = 0 ∨ ∃ i ≥ 2, k = Nat.fib i

private theorem adjacent {a : ℕ} (x : extended a) (y : extended (a+1)) : a ≤ 2 := by
  rcases x with zero | ⟨i,_,fi⟩
  · omega
  rcases y with zero | ⟨j,_,fj⟩
  · omega
  by_contra! large
  have ilarge : 4 ≤ i := by
    by_contra! small
    have up : Nat.fib i ≤ 2 := Nat.fib_mono (show i ≤ 3 by omega)
    omega
  have later : i+1 ≤ j := by
    by_contra! early
    have bad := Nat.fib_mono (by omega : j ≤ i)
    omega
  have gap : 2 ≤ Nat.fib (i-1) := Nat.fib_mono (show 3 ≤ i-1 by omega)
  have recurrence : Nat.fib (i+1) = Nat.fib (i-1) + Nat.fib i := by
    simpa only [show i-1+2 = i+1 by omega, show i-1+1 = i by omega] using
      (Nat.fib_add_two (n := i-1))
  have next := Nat.fib_mono later
  omega

private theorem no_extended {a : ℕ} (x : extended a) (y : extended (a+1))
    (z : extended (a+9)) : False := by
  have cap := adjacent x y
  rcases z with zero | ⟨j,_,fj⟩
  · omega
  by_cases early : j ≤ 6
  · have low : Nat.fib j ≤ 8 := Nat.fib_mono early
    omega
  · have high : 13 ≤ Nat.fib j := Nat.fib_mono (show 7 ≤ j by omega)
    omega

private theorem no_adjacent_squares {x y : ℕ} (hx : 0 < x) (eq : y^2=x^2+1) : False := by
  by_cases before : y ≤ x
  · have z := Nat.pow_le_pow_left before 2
    omega
  · have z := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2
    nlinarith

private def values : List ℕ := [2,3,4,5,6,7,9,10,11,12,14,17,22,25,26,27,28,30,33,35,38,43,46,56,59,64,65,67,69,77,80,85,90,93,98,114,119,145,153,169,170,171,172,174,177,182,190,203,224,234,237,242,258,297,313,378,381,386,402,441,442,443,444,446,449,454,462,475,496,530,546,585,611,619,635,674,779,818,988,991,996,1012,1051,1156,1157,1159,1161,1169,1177,1211,1245,1389,1428,1533,1598,1601,1606,1622,1661,1766,2038,2143,2585,2593,2609,2753,3025,3026,3027,3028,3030,3033,3038,3046,3059,3080,3114,3169,3258,3402,3635,4012,4182,4185,4190,4206,4245,4350,4622,5337,5609,6766,6769,6774,6790,6829,6934,7206,7921,7922,7923,7924,7926,7929,7934,7942,7955,7976,8010,8065,8154,8298,8531,8908,9518,9790,10505,10947,10955,10971,11115,11387,12102,13971,14686,17712,17715,17720,17736,17775,17880,18152,18867,20736,20737,20739,20741,20749,20757,20791,20825,20969,21113,21723,22333,24917,25632,27501,28658,28661,28666,28682,28721,28826,29098,29813,31682,36578,38447,46369,46377,46393,46537,46809,49393,54289]

private theorem rect_mem {s t : ℕ} (ok : Eligible s t) (hs : s ≤ 24) (ht : t ≤ 12) :
    shift s t ∈ values := by
  have table : ∀ a : Fin 25, ∀ b : Fin 13, 2 ≤ a.val → 2 ≤ b.val →
      (Nat.fastFib a.val % 2 = 1 ∨ Nat.fastFib b.val % 2 = 1) →
      Nat.fastFib a.val + (Nat.fastFib b.val)^2 ∈ values := by decide +kernel
  obtain ⟨os,ot,par⟩ := ok
  have parity := par.imp Nat.odd_iff.mp Nat.odd_iff.mp
  simpa only [shift,Nat.fastFib_eq] using table ⟨s,by omega⟩ ⟨t,by omega⟩ os ot
    (by simpa only [Nat.fastFib_eq] using parity)

private theorem rect_class {h : ℕ} (a : h ∈ values) (b : h+1 ∈ values)
    (c : h+9 ∈ values) (d : h+25 ∈ values) : h=2 ∨ h=3 ∨ h=5 := by
  have pass : values.all (fun k => decide (k+1 ∈ values → k+9 ∈ values → k+25 ∈ values →
    k=2 ∨ k=3 ∨ k=5)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp pass h a)) b c d

theorem exact_deficits {h : ℕ} : Realizes h ↔ h=2 ∨ h=3 ∨ h=5 := by
  constructor
  · intro realizations
    classical
    unfold Realizes at realizations
    choose s t ok eq using realizations
    obtain ⟨row,_,rm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
    obtain ⟨col,_,cm⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
    have v (j : Fin 4) : value s t j = h + delta j := eq j
    have bounded (j : Fin 4) : delta j ≤ 25 := by fin_cases j <;> decide
    have close (j k : Fin 4) : value s t j ≤ value s t k + 25 := by
      rw [v j,v k]
      have bound := bounded j
      omega
    have shapes := joint_reduction s t row col 12 25 (by decide) (by decide)
      (fun j => (ok j).1) (fun j => (ok j).2.1)
      (fun j => rm j (Finset.mem_univ j)) (fun j => cm j (Finset.mem_univ j)) close
    rcases shapes with ⟨b,ext⟩ | ⟨b,sq⟩ | rect
    · have transfer (j : Fin 4) : b ≤ h + delta j ∧ extended (h + delta j - b) := by
        rcases ext j with zero | ⟨i,hi,fi⟩
        · rw [v j] at zero
          exact ⟨by omega,Or.inl (by omega)⟩
        · rw [v j] at fi
          exact ⟨by omega,Or.inr ⟨i,hi,by omega⟩⟩
      have a : b ≤ h ∧ extended (h-b) := transfer 0
      have n : extended (h+1-b) := (transfer 1).2
      have q : extended (h+9-b) := (transfer 2).2
      exact False.elim (no_extended a.2 (by rwa [show h-b+1=h+1-b by omega])
        (by rwa [show h-b+9=h+9-b by omega]))
    · obtain ⟨x,hx,fx⟩ := sq 0
      obtain ⟨y,_,fy⟩ := sq 1
      rw [v] at fx fy
      change h+0 = b+(Nat.fib x)^2 at fx
      change h+1 = b+(Nat.fib y)^2 at fy
      exact False.elim (no_adjacent_squares (Nat.fib_pos.mpr (by omega : 0 < x)) (by omega : (Nat.fib y)^2=(Nat.fib x)^2+1))
    · have mem (j : Fin 4) : h + delta j ∈ values := by
        rw [←eq j]
        exact rect_mem (ok j) (rect j).1 (rect j).2
      exact rect_class (mem 0) (mem 1) (mem 2) (mem 3)
  · rintro (rfl | rfl | rfl)
    · intro j
      fin_cases j
      · exact ⟨2,2,by decide +kernel,by decide +kernel⟩
      · exact ⟨3,2,by decide +kernel,by decide +kernel⟩
      · exact ⟨3,4,by decide +kernel,by decide +kernel⟩
      · exact ⟨3,5,by decide +kernel,by decide +kernel⟩
    · intro j
      fin_cases j
      · exact ⟨3,2,by decide +kernel,by decide +kernel⟩
      · exact ⟨4,2,by decide +kernel,by decide +kernel⟩
      · exact ⟨4,4,by decide +kernel,by decide +kernel⟩
      · exact ⟨4,5,by decide +kernel,by decide +kernel⟩
    · intro j
      fin_cases j
      · exact ⟨2,3,by decide +kernel,by decide +kernel⟩
      · exact ⟨5,2,by decide +kernel,by decide +kernel⟩
      · exact ⟨5,4,by decide +kernel,by decide +kernel⟩
      · exact ⟨5,5,by decide +kernel,by decide +kernel⟩

def Common (n p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ ∀ j : Fin 4, ∃ s t, Eligible s t ∧ p+shift s t = n+delta j

theorem common_iff (n p : ℕ) : Common n p ↔
    p.Prime ∧ Odd p ∧ (p+2=n ∨ p+3=n ∨ p+5=n) := by
  constructor
  · rintro ⟨prime,odd,rows⟩
    obtain ⟨i,k,_,base⟩ := rows 0
    change p+shift i k=n+0 at base
    have real : Realizes (n-p) := by
      intro j
      obtain ⟨s,t,ok,eq⟩ := rows j
      exact ⟨s,t,ok,by omega⟩
    have cases := exact_deficits.mp real
    exact ⟨prime,odd,by omega⟩
  · rintro ⟨prime,odd,alt⟩
    have sub : n-p=2 ∨ n-p=3 ∨ n-p=5 := by omega
    refine ⟨prime,odd,?_⟩
    intro j
    obtain ⟨s,t,ok,eq⟩ := exact_deficits.mpr sub j
    exact ⟨s,t,ok,by omega⟩

theorem no_common_at_odd_square (m p : ℕ) (odd : Odd m) : ¬Common (m^2+2) p := by
  intro common
  obtain ⟨prime,op,alt⟩ := (common_iff _ _).mp common
  have pm := Nat.odd_iff.mp op
  have mm := Nat.odd_iff.mp (show Odd (m^2) from odd.pow)
  have same : p=m^2 := by omega
  exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (same ▸ prime)

theorem all_even_squares {m p : ℕ} (lo : 4 ≤ m) (even : Even m) :
    Common (m^2+2) p ↔ p.Prime ∧ p+3=m^2 := by
  have parity : m^2 % 2 = 0 := Nat.even_iff.mp (even.pow_of_ne_zero (by decide : 2 ≠ 0))
  constructor
  · intro com
    obtain ⟨prime,odd,alt⟩ := (common_iff _ _).mp com
    have po := Nat.odd_iff.mp odd
    have pair : p+1=m^2 ∨ p+3=m^2 := by omega
    rcases pair with one | three
    · obtain ⟨d,md⟩ : ∃ d, m=d+2 := ⟨m-2,by omega⟩
      have fac : p=(d+1)*(d+3) := by rw [md] at one; nlinarith
      exact False.elim (Nat.not_prime_mul (by omega : d+1 ≠ 1) (by omega : d+3 ≠ 1) (fac ▸ prime))
    · exact ⟨prime,three⟩
  · rintro ⟨prime,sum⟩
    exact (common_iff _ _).mpr ⟨prime,Nat.odd_iff.mpr (by omega),Or.inr (Or.inr (by omega))⟩

#print axioms exact_deficits
#print axioms common_iff
#print axioms no_common_at_odd_square
#print axioms all_even_squares
end A154258.FourSquareIntersection
