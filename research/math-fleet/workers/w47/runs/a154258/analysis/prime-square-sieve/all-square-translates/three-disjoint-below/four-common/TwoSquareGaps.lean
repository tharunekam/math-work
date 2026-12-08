import PatternReduction
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace A154258.TwoSquareGaps
open A154258.ShiftDifference A154258.CommonPattern

private theorem no_fib_gap {i j d : ℕ} (size : d=9 ∨ d=25)
    (eq : Nat.fib i+d = Nat.fib j) : False := by
  have ij : i < j := by
    by_contra! early
    have monotone := Nat.fib_mono early
    omega
  have small : j ≤ 10 := by
    by_contra! big
    have lower : 34 ≤ Nat.fib (j-2) := Nat.fib_mono (by omega : 9 ≤ j-2)
    have prev := Nat.fib_mono (show i ≤ j-2+1 by omega)
    have recurrence : Nat.fib j = Nat.fib (j-2)+Nat.fib (j-2+1) := by
      simpa only [show j-2+2=j by omega] using (Nat.fib_add_two (n:=j-2))
    omega
  have table : ∀ a b : Fin 11, Nat.fastFib a.val+9 ≠ Nat.fastFib b.val ∧
      Nat.fastFib a.val+25 ≠ Nat.fastFib b.val := by decide +kernel
  have z := table ⟨i,by omega⟩ ⟨j,by omega⟩
  simp only [Nat.fastFib_eq] at z
  change Nat.fib i + 9 ≠ Nat.fib j ∧ Nat.fib i + 25 ≠ Nat.fib j at z
  omega

private theorem no_square_gap {i j d : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (size : d=9 ∨ d=25) (eq : (Nat.fib i)^2+d=(Nat.fib j)^2) : False := by
  let x := Nat.fib i
  let y := Nat.fib j
  change x^2+d=y^2 at eq
  have xy : x < y := by
    by_contra! opp
    have sq := Nat.pow_le_pow_left opp 2
    omega
  have bound : y ≤ 13 := by
    obtain ⟨k,hy⟩ : ∃ k, y=k+1 := ⟨y-1,by omega⟩
    have le := Nat.pow_le_pow_left (show x ≤ k by omega) 2
    rw [hy] at eq ⊢
    have dcap : d ≤ 25 := by omega
    nlinarith
  have si : i < 8 := by
    by_contra! bad
    have up : 21 ≤ x := Nat.fib_mono bad
    omega
  have sj : j < 8 := by
    by_contra! bad
    have up : 21 ≤ y := Nat.fib_mono bad
    omega
  have table : ∀ a b : Fin 8, 2 ≤ a.val → 2 ≤ b.val →
      (Nat.fastFib a.val)^2+9 ≠ (Nat.fastFib b.val)^2 ∧
      (Nat.fastFib a.val)^2+25 ≠ (Nat.fastFib b.val)^2 := by decide +kernel
  have z := table ⟨i,si⟩ ⟨j,sj⟩ hi hj
  simp only [Nat.fastFib_eq] at z
  change x^2+9 ≠ y^2 ∧ x^2+25 ≠ y^2 at z
  omega

private def vals : List ℕ := [2,3,4,5,6,7,9,10,11,12,14,17,22,25,26,27,28,30,33,35,38,43,46,56,59,64,65,67,69,77,80,85,90,93,98,114,119,145,153,169,170,171,172,174,177,182,190,203,224,234,237,242,258,297,313,378,381,386,402,441,442,443,444,446,449,454,462,475,496,530,546,585,611,619,635,674,779,818,988,991,996,1012,1051,1156,1157,1159,1161,1169,1177,1211,1245,1389,1428,1533,1598,1601,1606,1622,1661,1766,2038,2143,2585,2593,2609,2753,3025,3026,3027,3028,3030,3033,3038,3046,3059,3080,3114,3169,3258,3402,3635,4012,4182,4185,4190,4206,4245,4350,4622,5337,5609,6766,6769,6774,6790,6829,6934,7206,7921,7922,7923,7924,7926,7929,7934,7942,7955,7976,8010,8065,8154,8298,8531,8908,9518,9790,10505,10947,10955,10971,11115,11387,12102,13971,14686,17712,17715,17720,17736,17775,17880,18152,18867,20736,20737,20739,20741,20749,20757,20791,20825,20969,21113,21723,22333,24917,25632,27501,28658,28661,28666,28682,28721,28826,29098,29813,31682,36578,38447,46369,46377,46393,46537,46809,49393,54289]

private theorem mem_vals {s t : ℕ} (ok : Eligible s t) (hs : s ≤ 24) (ht : t ≤ 12) :
    shift s t ∈ vals := by
  have table : ∀ a : Fin 25, ∀ b : Fin 13, 2 ≤ a.val → 2 ≤ b.val →
      (Nat.fastFib a.val % 2 = 1 ∨ Nat.fastFib b.val % 2 = 1) →
      Nat.fastFib a.val + (Nat.fastFib b.val)^2 ∈ vals := by decide +kernel
  obtain ⟨os,ot,par⟩ := ok
  have parity := par.imp Nat.odd_iff.mp Nat.odd_iff.mp
  simpa only [shift,Nat.fastFib_eq] using table ⟨s,by omega⟩ ⟨t,by omega⟩ os ot
    (by simpa only [Nat.fastFib_eq] using parity)

def Off (u : ℕ) : Prop := ∃ s t, Eligible s t ∧ shift s t = u

private theorem classify {h d : ℕ} (size : d=9 ∨ d=25) (a : Off h) (b : Off (h+d)) :
    h ∈ vals ∧ h+d ∈ vals := by
  classical
  let gap (k : Fin 2) := if k=0 then 0 else d
  have rows (k : Fin 2) : Off (h+gap k) := by fin_cases k <;> simp [gap,a,b]
  choose s t ok eq using (show ∀ k : Fin 2, ∃ i j, Eligible i j ∧ shift i j=h+gap k from rows)
  obtain ⟨r,_,rm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  obtain ⟨c,_,cm⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have v (k : Fin 2) : value s t k=h+gap k := eq k
  have close (j k : Fin 2) : value s t j ≤ value s t k + 25 := by
    rw [v j,v k]
    by_cases z : j=0
    · simp only [gap,z,if_true]; omega
    · simp only [gap,z,if_false]; omega
  have shapes := joint_reduction s t r c 12 25 (by decide) (by decide)
    (fun k => (ok k).1) (fun k => (ok k).2.1)
    (fun k => rm k (Finset.mem_univ k)) (fun k => cm k (Finset.mem_univ k)) close
  have first : value s t 0=h := v 0
  have second : value s t 1=h+d := v 1
  rcases shapes with ⟨w,f⟩ | ⟨w,f⟩ | rect
  · have any (k : Fin 2) : ∃ i, value s t k=w+Nat.fib i := by
      rcases f k with zero | ⟨i,_,fi⟩
      · exact ⟨0,by simpa only [Nat.fib_zero,Nat.add_zero] using zero⟩
      · exact ⟨i,fi⟩
    obtain ⟨i,fi⟩ := any 0
    obtain ⟨j,fj⟩ := any 1
    exact False.elim (no_fib_gap size (by omega : Nat.fib i+d=Nat.fib j))
  · obtain ⟨i,si,fi⟩ := f 0
    obtain ⟨j,sj,fj⟩ := f 1
    exact False.elim (no_square_gap si sj size (by omega : (Nat.fib i)^2+d=(Nat.fib j)^2))
  · have item (k : Fin 2) : value s t k ∈ vals :=
      mem_vals (ok k) (rect k).1 (rect k).2
    exact ⟨first ▸ item 0,second ▸ item 1⟩

private def nine : List ℕ := [2,3,5,17,26,56]
private def twentyfive : List ℕ := [2,3,5,10,65,145]

theorem exact_pair_nine {h : ℕ} (x : Off h) (y : Off (h+9)) : h ∈ nine := by
  obtain ⟨ha,hb⟩ := classify (Or.inl rfl) x y
  have pass : vals.all (fun k => decide (k+9 ∈ vals → k ∈ nine)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp pass h ha)) hb

theorem exact_pair_twentyfive {h : ℕ} (x : Off h) (y : Off (h+25)) : h ∈ twentyfive := by
  obtain ⟨ha,hb⟩ := classify (Or.inr rfl) x y
  have pass : vals.all (fun k => decide (k+25 ∈ vals → k ∈ twentyfive)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp pass h ha)) hb

def Witness (n p : ℕ) : Prop := p.Prime ∧ Odd p ∧ ∃ u, Off u ∧ p+u=n

private instance (s t : ℕ) : Decidable (Eligible s t) := by unfold Eligible; infer_instance

private theorem make {m p d h s t : ℕ} (prime : p.Prime) (odd : Odd p)
    (common : p+d=m^2) (eligible : Eligible s t) (eq : shift s t=d+h) :
    Witness (m^2+h) p := ⟨prime,odd,_,⟨s,t,eligible,eq⟩,by omega⟩

theorem two_eleven (m p : ℕ) (odd : Odd m) :
    Witness (m^2+2) p ∧ Witness (m^2+11) p ↔ p.Prime ∧ (p+24=m^2 ∨ p+54=m^2) := by
  have mo := Nat.odd_iff.mp (show Odd (m^2) from odd.pow)
  constructor
  · rintro ⟨⟨prime,op,u,su,eu⟩,⟨_,_,v,sv,ev⟩⟩
    have eq : v=u+9 := by omega
    have mem := exact_pair_nine su (eq ▸ sv)
    simp only [nine,List.mem_cons,List.not_mem_nil,or_false] at mem
    have po := Nat.odd_iff.mp op
    have ns : p ≠ m^2 := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (h ▸ prime)
    exact ⟨prime,by omega⟩
  · rintro ⟨prime,alt⟩
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    rcases alt with low | high
    · exact ⟨make (s:=2) (t:=5) prime op low (by decide +kernel) (by decide +kernel),
        make (s:=9) (t:=2) prime op low (by decide +kernel) (by decide +kernel)⟩
    · exact ⟨make (s:=10) (t:=2) prime op high (by decide +kernel) (by decide +kernel),
        make (s:=2) (t:=6) prime op high (by decide +kernel) (by decide +kernel)⟩

theorem two_twentyseven (m p : ℕ) (odd : Odd m) :
    Witness (m^2+2) p ∧ Witness (m^2+27) p ↔ p.Prime ∧ p+8=m^2 := by
  have mo := Nat.odd_iff.mp (show Odd (m^2) from odd.pow)
  constructor
  · rintro ⟨⟨prime,op,u,su,eu⟩,⟨_,_,v,sv,ev⟩⟩
    have eq : v=u+25 := by omega
    have mem := exact_pair_twentyfive su (eq ▸ sv)
    simp only [twentyfive,List.mem_cons,List.not_mem_nil,or_false] at mem
    have po := Nat.odd_iff.mp op
    have ns : p ≠ m^2 := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (h ▸ prime)
    exact ⟨prime,by omega⟩
  · rintro ⟨prime,eq⟩
    have op : Odd p := Nat.odd_iff.mpr (by omega)
    exact ⟨make (s:=2) (t:=4) prime op eq (by decide +kernel) (by decide +kernel),
      make (s:=9) (t:=2) prime op eq (by decide +kernel) (by decide +kernel)⟩

theorem no_common_on_three (m p : ℕ) (odd : Odd m) :
    ¬(Witness (m^2+2) p ∧ Witness (m^2+11) p ∧ Witness (m^2+27) p) := by
  rintro ⟨a,b,c⟩
  have left := ((two_eleven m p odd).mp ⟨a,b⟩).2
  have right := ((two_twentyseven m p odd).mp ⟨a,c⟩).2
  omega

#print axioms two_eleven
#print axioms two_twentyseven
#print axioms no_common_on_three
end A154258.TwoSquareGaps
