import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1

-- Credit: @tharunekam
-- The sound ternary search and its accelerated kernel evaluator are from
-- the K4Split reduction by @astandrik. The registered 991/1531 starting state is new.
open Finset
open scoped BigOperators

namespace Prefix991

open private SharpCheck.Kset SharpCheck.tops SharpCheck.Inv SharpCheck.cfgOf SharpCheck.CutOK SharpCheck.run SharpCheck.tablesOf
  BalanceProfile.sharpCfg FastSharp.runOf from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

private abbrev State := ℕ × ℕ × List ℕ × ℕ × ℕ

private def Covers (st : State) : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    SharpCheck.Inv T st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 → False

private def root : State :=
  (10221234129378088058880, 6386313003147854759455, [1531,991,127,73,43,23],1531,4)

private theorem of_check {bits : ℕ} (bound : (2:ℕ)^bits ≤ 2^128)
    {tab : List (List (ℕ × ℕ) × ℕ)} (table_eq : SharpCheck.tablesOf 8 bits = tab)
    {st : State} {frontier : List State} (covered : ∀ s ∈ frontier, Covers s)
    (checked : FastSharp.runOf 12 8 bits tab frontier
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ≠ 0) : Covers st := by
  intro p prime high residue far T allowed balance inv
  have above := lt_of_le_of_lt bound far
  have normal : (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) above allowed normal
  let cfg := SharpCheck.cfgOf 12 8 bits tab
  have cuts : SharpCheck.CutOK cfg T := by
    have canonical := BalanceProfile.sharp_cuts (bits := bits) profile (by decide)
    unfold BalanceProfile.sharpCfg at canonical
    rwa [table_eq] at canonical
  refine SharpCheck.run_sound (C := cfg) profile (by change (2:ℕ) ≤ 8; decide) cuts frontier
    (fun s mem h => covered s mem p prime high residue far T allowed balance h)
    96 st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 ?_ inv
  rw [← FastSharp.runOf_eq 12 8 bits tab]
  exact checked

private theorem close (h : Covers root) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1.H2 := by
  intro p prime high residue far T allowed balance fixed
  have inv : SharpCheck.Inv T 10221234129378088058880 6386313003147854759455
      [1531,991,127,73,43,23] 1531 4 := by
    unfold SharpCheck.Inv SharpCheck.Kset
    rw [fixed]
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
    have ht : ([1531,991,127,73,43,23] : List ℕ).toFinset =
        SharpCheck.tops ({5,11,19,23,31,37,43,73,127,383,991,1531} : Finset ℕ) := by decide +kernel
    intro t
    simpa only [List.mem_toFinset] using Finset.ext_iff.mp ht t
  exact h p prime high residue far T allowed balance inv

end Prefix991
