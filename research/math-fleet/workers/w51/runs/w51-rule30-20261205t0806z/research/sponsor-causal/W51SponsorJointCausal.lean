import W51Word353353
import W51SponsorGapRigidity
import W51SponsorGapCoding

/-! Two physical strip exclusions refine the intersection of the kit's thirty-word
and thirty-one-word period-two languages. The separation uses an explicit
aperiodic trace accepted at every horizon by both earlier languages. -/
namespace W51.SponsorJointCausal

open Ruliology.CellularAutomata
open Rule30Jen Rule30Prize
open Rule30PeriodTwoWidth13 (AltFrom tr rowNat tr_rowNat alt_guard alt_guard0
  not_eventually_const exists_half)
open Rule30PeriodTwoSideways (u)
open Rule30PeriodTwoExclusions (cellRight cell_eq_drv_altCol kickOfLeft AvoidsWordBefore)
open Rule30GateTrapWords (Reads)
open Rule30PeriodTwoGE6Exclusions (GE2ThirtyWords lang_GE2ThirtyWords)
open Rule30PeriodTwoPure35Exclusions (GE2Pure35Refined lang_GE2Pure35Refined)
open W51.SponsorGapCore (kick wall sparse aperiodic)
open W51.SponsorGapRigidity (slot pulse switch_word)

def Joint (b : Nat → Bool) (m : Nat) : Prop :=
  GE2ThirtyWords b m ∧ GE2Pure35Refined b m ∧
  AvoidsWordBefore b m W51.CausalW51Word353353.word ∧
  AvoidsWordBefore b m W51.CausalW51Word5535535.word

private theorem avoids_of_strip {T k : Nat} (alt : AltFrom T) (late : 1≤k)
    (w : List Bool) (strip : ∀ R s, 1≤s → ¬Reads (u R) s w) (m : Nat) :
    AvoidsWordBefore (fun t => cell (T+2*k+1+t) (-1)) m w := by
  intro j _ occurs
  apply strip (cellRight T) (k+j) (by omega)
  intro i inside
  have agree : kickOfLeft (fun t => cell (T+2*k+1+t) (-1)) (j+i) =
      u (cellRight T) (k+j+i) := by
    dsimp only [kickOfLeft]
    rw [show T+2*k+1+2*(j+i)=T+2*(k+j+i)+1 by omega,
      ← Rule30PeriodTwo.p1_odd alt (k+j+i),
      show T+2*(k+j+i)+1=T+(2*(k+j+i)+1) by omega]
    exact cell_eq_drv_altCol alt (2*(k+j+i)+1) 1
  rw [←agree]
  exact occurs i inside

theorem language (T : Nat) (alt : AltFrom T) :
    ∃ K, ∀ k, K≤k → cell (T+2*k+1) (-1)=false →
      ∀ m, Joint (fun t => cell (T+2*k+1+t) (-1)) m := by
  obtain ⟨A,first⟩ := lang_GE2ThirtyWords T alt
  obtain ⟨B,second⟩ := lang_GE2Pure35Refined T alt
  refine ⟨A+B+1,fun k late white m => ?_⟩
  exact ⟨first k (by omega) white m, second k (by omega) white m,
    avoids_of_strip alt (by omega) _ W51.CausalW51Word353353.forbidden m,
    avoids_of_strip alt (by omega) _ W51.CausalW51Word5535535.forbidden m⟩

private theorem some_white (T K : Nat) (alt : AltFrom T) :
    ∃ k, K≤k ∧ cell (T+2*k+1) (-1)=false := by
  apply Classical.byContradiction
  intro noneWhite
  apply not_eventually_const (rowNat T) (2*K)
  intro t late
  rw [tr_rowNat T (alt_guard0 alt) t]
  obtain ⟨j,rfl|rfl⟩ := exists_half t
  · exact Rule30PeriodTwo.m1_even alt j
  · rw [show T+(2*j+1)=T+2*j+1 by omega]
    cases flag : cell (T+2*j+1) (-1) with
    | false => exact (noneWhite ⟨j,by omega,flag⟩).elim
    | true => rfl

theorem finite_seed_of_period_two (T0 : Nat) (clock : ∀ t, T0≤t → center (t+2)=center t) :
    ∃ X : Nat, ∀ m, Joint (tr X) m := by
  obtain ⟨T,alt⟩ := Rule30PeriodTwo.normalize clock
  obtain ⟨K,lang⟩ := language T alt
  obtain ⟨k,late,white⟩ := some_white T K alt
  refine ⟨rowNat (T+2*k+1),fun m => ?_⟩
  have same : tr (rowNat (T+2*k+1)) = fun t => cell (T+2*k+1+t) (-1) :=
    funext (tr_rowNat _ (alt_guard alt k))
  rw [same]
  exact lang k late white m

theorem no_period_two_of_no_seed (noneSeed : ∀ X : Nat, ¬∀ m, Joint (tr X) m) :
    ¬∃ T, ∀ t, T≤t → center (t+2)=center t := by
  rintro ⟨T,clock⟩
  obtain ⟨X,survives⟩ := finite_seed_of_period_two T clock
  exact noneSeed X survives

private theorem sample_table : ∀ b : Bool, ∀ r : Fin 18, kick b (2*r.val)=slot b r.val := by
  decide +kernel

theorem sampled_kick (a : Nat → Bool) (j : Nat) : kickOfLeft (wall a) j=pulse a j := by
  change !(!kick (a (2*j/36)) (2*j%36))=slot (a (j/18)) (j%18)
  rw [Bool.not_not,show 2*j/36=j/18 by omega,show 2*j%36=2*(j%18) by omega]
  exact sample_table _ ⟨j%18,Nat.mod_lt _ (by decide)⟩

theorem strict_aperiodic :
    ∃ b : Nat → Bool, (∀ m, GE2ThirtyWords b m ∧ GE2Pure35Refined b m) ∧
      (∀ T P, 0<P → ¬∀ t, T≤t → b (t+P)=b t) ∧ ¬Joint b 63 := by
  refine ⟨wall sparse,W51.SponsorGapCoding.both sparse,aperiodic,?_⟩
  intro newer
  apply newer.2.2.2 31 (by decide)
  have read := switch_word sparse 2 (by decide) (by decide) (by decide)
  intro i small
  rw [sampled_kick]
  exact read i small

#print axioms language
#print axioms finite_seed_of_period_two
#print axioms no_period_two_of_no_seed
#print axioms sampled_kick
#print axioms strict_aperiodic
end W51.SponsorJointCausal
