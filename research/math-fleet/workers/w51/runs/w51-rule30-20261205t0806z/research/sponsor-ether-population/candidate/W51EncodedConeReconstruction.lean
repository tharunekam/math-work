import W51FiniteConeReconstruction
import W51SponsorTwoSidedOrbit

/-! A prescribed finite center trace leaves exactly one finite light cone
for each choice of its initial eastern bits. The sponsor supplies infinite
existence; the uniqueness proof here uses only the observed finite cone. -/
namespace W51.EncodedConeReconstruction

open Ruliology.CellularAutomata
open Rule30Realization (conf evol realize)
open Rule30PeriodTwoWidth13 (enc_lt)
open W51.SponsorTwoSidedPopulation (config Pass cone)
open W51.SponsorTwoSidedOrbit (mask mask_agrees)

def IsWindow (b : Nat → Bool) (h : Nat) (right : Nat → Bool) (y : Nat) :=
  y<2^(2*h) ∧ Pass b y h ∧ ∀ j, j<h → y.testBit (2*j+1)=right j

theorem unique_mask (b : Nat → Bool) (h : Nat) (right : Nat → Bool) :
    ∃ y, IsWindow b h right y ∧ ∀ z, IsWindow b h right z → z=y := by
  let r := fun p : Int => right (p.toNat-1)
  let x := conf r b
  let y := mask x h
  have trueCenter : x 0=b 0 := (realize r b).2 0
  have observe : Pass b y h := by
    intro t inside
    rw [←trueCenter]
    exact (cone _ _ t 0 (fun p lo hi => mask_agrees x h p (by omega) (by omega))).trans ((realize r b).2 t)
  have onRight (j : Nat) (small : j<h) : y.testBit (2*j+1)=right j := by
    have m := mask_agrees x h (.ofNat (j+1)) (by change -(h:Int)≤((j+1:Nat):Int); omega)
      (by change ((j+1:Nat):Int)≤h; omega)
    change y.testBit (2*j+1)=x (.ofNat (j+1)) at m
    exact m.trans ((realize r b).1 (.ofNat (j+1)) (by change (1 : Int) ≤ ((j+1 : Nat) : Int); omega))
  have ys : y<2^(2*h) := enc_lt _ _
  refine ⟨y,⟨ys,observe,onRight⟩,?_⟩
  rintro z ⟨zs,pass,same⟩
  have edges : ∀ p : Int, 0≤p → p≤h → config (b 0) z p=config (b 0) y p := by
    intro p lo hi
    cases p with
    | negSucc d => omega
    | ofNat d =>
      cases d with
      | zero => rfl
      | succ d =>
        change ((d+1 : Nat) : Int)≤h at hi
        exact (same d (by omega)).trans (onRight d (by omega)).symm
  have region := W51.FiniteConeReconstruction.recover (config (b 0) z) (config (b 0) y) h edges
    (fun t le => (pass t le).trans (observe t le).symm)
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i<2*h
  · let d := i/2
    rcases Nat.mod_two_eq_zero_or_one i with e|e
    · have idx : 2*d=i := by dsimp only [d]; omega
      have w := region (.negSucc d) (by change -(h:Int)≤-((d+1 : Nat) : Int); omega)
        (by change -((d+1 : Nat) : Int)≤h; omega)
      change z.testBit (2*d)=y.testBit (2*d) at w
      simpa only [idx] using w
    · have idx : 2*d+1=i := by dsimp only [d]; omega
      simpa only [idx] using (same d (by omega)).trans (onRight d (by omega)).symm
  · have bound : 2^(2*h)≤2^i := Nat.pow_le_pow_of_le (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le zs bound),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ys bound)]

#print axioms unique_mask
end W51.EncodedConeReconstruction
