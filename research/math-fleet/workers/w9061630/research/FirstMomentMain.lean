import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3
import ReciprocalIntervals
import CutoffBounds
import PrimeBlockInjection

-- BEGIN FINAL THEOREM
open Filter Finset

theorem OMA.solution :
    OMA.R_Erdos358_erdos_358_variants_prime_set_density_representation_R3.H1 := by
  change ∀ᶠ x : ℕ in Filter.atTop, x ≤ 2 * (Erdos358PrimeBlocks.blocks x).card
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp Erdos358FirstMoment.eventually_prime_window
  let B := max N (2^100)
  refine Filter.eventually_atTop.mpr ⟨B^100,?_⟩
  intro x hx
  obtain ⟨n,hn,low,high⟩ := Erdos358Cutoff.exists_cutoff B x hx
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have nbig : 2^100 ≤ n := (le_max_right _ _).trans hn
  let P := Erdos358FirstMoment.primesBetween (n^52) (n^99)
  have member {p : ℕ} (hp : p ∈ P) : (n^52<p ∧ p≤n^99) ∧ Nat.Prime p := by
    simpa only [P,Erdos358FirstMoment.primesBetween,Finset.mem_filter,Finset.mem_Ioc] using hp
  have hmass : (13:ℝ)/25 ≤ ∑ p ∈ P, (p:ℝ)⁻¹ := by
    apply (by norm_num : (13:ℝ)/25 ≤ 53/100).trans
    simpa only [P,Erdos358FirstMoment.recipMass,one_div] using hN n hnN
  have many := Erdos358Cutoff.window_floor_mass P (by omega : 50≤n) low
    (fun _ hp => ⟨(member hp).2.pos,(member hp).1.2⟩) hmass
  have counted := Erdos358PrimeBlocks.sum_div_le_card P x
    (fun _ hp => (member hp).2)
    (fun _ hp => (Erdos358Cutoff.upper_prime_lt (by omega : 2≤n) low (member hp).1.2).le)
    (fun _ hp => Erdos358Cutoff.window_predecessors nbig high (member hp).1.1)
  exact many.trans (Nat.mul_le_mul_left 2 counted)
