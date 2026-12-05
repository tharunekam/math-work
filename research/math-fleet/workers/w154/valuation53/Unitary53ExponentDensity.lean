import FiniteMultipleSieve
import Unitary53SquareChains
import Unitary53OddLevel18
import Unitary53OddLevel24
import Unitary53OddLevel25
import Unitary53OddLevel26
import Unitary53OddLevel27
import Unitary53OddLevel28

/-! Finite-prefix bounds on normalized exponents of 53 in unitary perfect numbers.
The table uses forty established odd-cofactor obstructions and twenty dyadic
obstructions. The accompanying exact enumeration uses all seventy-two cofactors. -/
namespace Unitary53ExponentDensity

open FiniteMultipleSieve

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def period : ℕ := 111265685466382281150023424814979481600

def limitPerPeriod : ℕ := 434534138109548518973551224472912725

private def row (a : ℕ) (ds : List ℕ) : Row := (a, 2*a :: ds.map (fun d => a*d))

private def rows : List Row :=
  [row 64 [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97],
   row 4096 [3, 11, 13, 17, 23, 31, 35, 43],
   row 8192 [3, 11, 13, 37, 61, 73],
   row 16384 [17, 21, 25, 33, 37, 41],
   row 32768 [3, 5, 13, 23],
   row 65536 [7, 9, 11, 15, 19],
   row 262144 [],
   row 524288 [],
   row 2097152 [],
   row 8388608 [],
   row 33554432 [],
   row 134217728 [],
   row 536870912 [],
   row 1073741824 [],
   row 4294967296 [],
   row 17179869184 [],
   row 34359738368 [],
   row 68719476736 [],
   (274877906944, [])]

private theorem valid_period : ∀ r ∈ rows, r.1 ∣ period ∧ ∀ d ∈ r.2, d ∣ period := by
  decide +kernel

private theorem count_18 : count period 64 (row 64 [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]).2 =
    420286454043375196232939860918272000 := by decide +kernel

private theorem count_24 : count period 4096 (row 4096 [3, 11, 13, 17, 23, 31, 35, 43]).2 =
    6281197196440250512148589969408000 := by decide +kernel

private theorem count_25 : count period 8192 (row 8192 [3, 11, 13, 37, 61, 73]).2 =
    3586138731275815142293587886080000 := by decide +kernel

private theorem count_26 : count period 16384 (row 16384 [17, 21, 25, 33, 37, 41]).2 =
    2697940154292254292136850809159680 := by decide +kernel

private theorem count_27 : count period 32768 (row 32768 [3, 5, 13, 23]).2 =
    799489535515654455378774086123520 := by decide +kernel

private theorem count_28 : count period 65536 (row 65536 [7, 9, 11, 15, 19]).2 =
    529178064756155583290112422707200 := by decide +kernel

private theorem count_30 : count period 262144 (row 262144 []).2 =
    212222453053249895381972169523200 := by decide +kernel

private theorem count_31 : count period 524288 (row 524288 []).2 =
    106111226526624947690986084761600 := by decide +kernel

private theorem count_33 : count period 2097152 (row 2097152 []).2 =
    26527806631656236922746521190400 := by decide +kernel

private theorem count_35 : count period 8388608 (row 8388608 []).2 =
    6631951657914059230686630297600 := by decide +kernel

private theorem count_37 : count period 33554432 (row 33554432 []).2 =
    1657987914478514807671657574400 := by decide +kernel

private theorem count_39 : count period 134217728 (row 134217728 []).2 =
    414496978619628701917914393600 := by decide +kernel

private theorem count_41 : count period 536870912 (row 536870912 []).2 =
    103624244654907175479478598400 := by decide +kernel

private theorem count_42 : count period 1073741824 (row 1073741824 []).2 =
    51812122327453587739739299200 := by decide +kernel

private theorem count_44 : count period 4294967296 (row 4294967296 []).2 =
    12953030581863396934934824800 := by decide +kernel

private theorem count_46 : count period 17179869184 (row 17179869184 []).2 =
    3238257645465849233733706200 := by decide +kernel

private theorem count_47 : count period 34359738368 (row 34359738368 []).2 =
    1619128822732924616866853100 := by decide +kernel

private theorem count_48 : count period 68719476736 (row 68719476736 []).2 =
    809564411366462308433426550 := by decide +kernel

private theorem count_tail : count period 274877906944 [] = 404782205683231154216713275 := by decide +kernel

private theorem table_sum : total period rows = limitPerPeriod := by
  change (count period 64 (row 64 [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97]).2 +
      (count period 4096 (row 4096 [3, 11, 13, 17, 23, 31, 35, 43]).2 +
      (count period 8192 (row 8192 [3, 11, 13, 37, 61, 73]).2 +
      (count period 16384 (row 16384 [17, 21, 25, 33, 37, 41]).2 +
      (count period 32768 (row 32768 [3, 5, 13, 23]).2 +
      (count period 65536 (row 65536 [7, 9, 11, 15, 19]).2 +
      (count period 262144 (row 262144 []).2 +
      (count period 524288 (row 524288 []).2 +
      (count period 2097152 (row 2097152 []).2 +
      (count period 8388608 (row 8388608 []).2 +
      (count period 33554432 (row 33554432 []).2 +
      (count period 134217728 (row 134217728 []).2 +
      (count period 536870912 (row 536870912 []).2 +
      (count period 1073741824 (row 1073741824 []).2 +
      (count period 4294967296 (row 4294967296 []).2 +
      (count period 17179869184 (row 17179869184 []).2 +
      (count period 34359738368 (row 34359738368 []).2 +
      (count period 68719476736 (row 68719476736 []).2 +
      (count period 274877906944 [] + 0))))))))))))))))))) = limitPerPeriod
  simp only [count_18, count_24, count_25, count_26, count_27, count_28, count_30, count_31, count_33, count_35, count_37, count_39, count_41, count_42, count_44, count_46, count_47, count_48, count_tail] <;> decide +kernel

private theorem enter_row {N u e a : ℕ} {ds : List ℕ}
    (positive : 0 < u) (bound : u ≤ N) (he : e = 4096*u)
    (dv : a ∣ u) (nd : ¬2*a ∣ u)
    (excluded : ∀ d ∈ ds, e % (2*((4096*a)*d)) ≠ (4096*a)*d) :
    u ∈ members N (row a ds).1 (row a ds).2 := by
  refine mem_members.mpr ⟨positive, bound, dv, ?_⟩
  intro x hx
  change x ∈ 2*a :: ds.map (fun d => a*d) at hx
  rcases List.mem_cons.mp hx with high | image
  · simpa only [high] using nd
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp image
    intro dx
    apply excluded d hd
    rw [he]
    exact scaled_remainder dx nd

/-- The normalized exponents actually realized in a positive prefix. -/
noncomputable def realized (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc 0 N).filter fun u => ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) ∧ n.factorization 53 = 4096*u

private theorem realized_subset (N : ℕ) : realized N ⊆ covered N rows := by
  classical
  intro u hu
  obtain ⟨within, n, hyp, unique, he⟩ := Finset.mem_filter.mp hu
  obtain ⟨positive, bound⟩ := Finset.mem_Ioc.mp within
  have banned (a : ℕ) (dv : a ∣ u) (nd : ¬2*a ∣ u)
      (obstruction : n.factorization 53 % (2*(4096*a)) ≠ 4096*a) : False := by
    apply obstruction
    rw [he]
    have divOne : a*1 ∣ u := by simpa only [Nat.mul_one] using dv
    simpa only [Nat.mul_one] using (scaled_remainder (K := 4096) divOne nd)
  rcases dyadic_partition 38 u with tail | ⟨j, hj, dv, nd⟩
  · apply mem_covered.mpr
    exact ⟨(274877906944, []), by decide, mem_members.mpr ⟨positive, bound, tail, by simp⟩⟩
  · interval_cases j
    · exact (banned 1 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 12 (by decide))).elim
    · exact (banned 2 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 13 (by decide))).elim
    · exact (banned 4 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 14 (by decide))).elim
    · exact (banned 8 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 15 (by decide))).elim
    · exact (banned 16 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 16 (by decide))).elim
    · exact (banned 32 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 17 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 64 [5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97] : List ℕ), d ∈ ([5, 7, 11, 13, 17, 23, 47, 71, 83, 93, 97] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel18.exclusions hyp unique d (sub d member)
    · exact (banned 128 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 19 (by decide))).elim
    · exact (banned 256 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 20 (by decide))).elim
    · exact (banned 512 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 21 (by decide))).elim
    · exact (banned 1024 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 22 (by decide))).elim
    · exact (banned 2048 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 23 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 4096 [3, 11, 13, 17, 23, 31, 35, 43], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([3, 11, 13, 17, 23, 31, 35, 43] : List ℕ), d ∈ ([3, 11, 13, 17, 23, 31, 35, 43, 47, 59, 71, 73, 107, 125] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel24.exclusions hyp unique d (sub d member)
    · apply mem_covered.mpr
      refine ⟨row 8192 [3, 11, 13, 37, 61, 73], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([3, 11, 13, 37, 61, 73] : List ℕ), d ∈ ([3, 11, 13, 37, 61, 73, 95, 101, 107, 109, 115, 119] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel25.exclusions hyp unique d (sub d member)
    · apply mem_covered.mpr
      refine ⟨row 16384 [17, 21, 25, 33, 37, 41], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([17, 21, 25, 33, 37, 41] : List ℕ), d ∈ ([17, 21, 25, 33, 37, 41, 43, 47, 53, 69, 71, 81, 107, 113] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel26.exclusions hyp unique d (sub d member)
    · apply mem_covered.mpr
      refine ⟨row 32768 [3, 5, 13, 23], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([3, 5, 13, 23] : List ℕ), d ∈ ([3, 5, 13, 23, 121] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel27.exclusions hyp unique d (sub d member)
    · apply mem_covered.mpr
      refine ⟨row 65536 [7, 9, 11, 15, 19], by decide, enter_row positive bound he dv nd ?_⟩
      have sub : ∀ d ∈ ([7, 9, 11, 15, 19] : List ℕ), d ∈ ([7, 9, 11, 15, 19, 29, 37, 39, 41, 59, 65, 71, 73, 103, 109, 125] : List ℕ) := by decide
      exact fun d member => Unitary53OddLevel28.exclusions hyp unique d (sub d member)
    · exact (banned 131072 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 29 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 262144 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · apply mem_covered.mpr
      refine ⟨row 524288 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 1048576 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 32 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 2097152 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 4194304 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 34 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 8388608 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 16777216 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 36 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 33554432 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 67108864 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 38 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 134217728 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 268435456 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 40 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 536870912 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · apply mem_covered.mpr
      refine ⟨row 1073741824 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 2147483648 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 43 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 4294967296 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 8589934592 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 45 (by decide))).elim
    · apply mem_covered.mpr
      refine ⟨row 17179869184 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · apply mem_covered.mpr
      refine ⟨row 34359738368 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · apply mem_covered.mpr
      refine ⟨row 68719476736 [], by decide, enter_row positive bound he dv nd ?_⟩
      simp
    · exact (banned 137438953472 dv nd (Unitary53SquareChains.twenty_exclusions hyp unique 49 (by decide))).elim

/-- Every complete block of periods gives a finite counting bound. -/
theorem complete_periods (k : ℕ) :
    (realized (k*period)).card ≤ k*limitPerPeriod := by
  calc (realized (k*period)).card ≤ (covered (k*period) rows).card :=
         Finset.card_le_card (realized_subset _)
       _ ≤ total (k*period) rows := card_covered_le _ _
       _ = k*limitPerPeriod := by rw [total_scale period k rows valid_period, table_sum]

/-- A bound for every initial segment, including one partially filled period. -/
theorem prefix_count (N : ℕ) :
    (realized N).card ≤ (N/period+1)*limitPerPeriod := by
  calc (realized N).card ≤ (covered N rows).card := Finset.card_le_card (realized_subset N)
       _ ≤ (N/period+1)*total period rows := prefix_bound (by decide) rows valid_period
       _ = _ := by rw [table_sum]

/-- Fewer than one in 256 normalized exponents can occur on complete periods. -/
theorem less_than_one_in_256 {k : ℕ} (positive : 0 < k) :
    256*(realized (k*period)).card < k*period := by
  have margin : 256*limitPerPeriod < period := by decide +kernel
  calc 256*(realized (k*period)).card ≤ 256*(k*limitPerPeriod) :=
         Nat.mul_le_mul_left 256 (complete_periods k)
       _ = k*(256*limitPerPeriod) := by ring
       _ < k*period := Nat.mul_lt_mul_of_pos_left margin positive

end Unitary53ExponentDensity
