import W51FinitePopulation
import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-! A finite population bound on the entire initial configuration permits
a uniform escape horizon independent of the positions of its black cells.
The trace and the initial center bit are arbitrary. -/
namespace W51.SponsorTwoSidedPopulation

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30PeriodTwoSideways (FinConfig)
open Rule30PeriodTwoWidth13 (wtH enc testBit_enc)
open W51.FinitePopulation

/-- Bit pair 2j,2j+1 records the two cells at distance j+1, west first. -/
def config (center : Bool) (y : Nat) : Int → Bool
  | .ofNat 0 => center
  | .ofNat (q+1) => y.testBit (2*q+1)
  | .negSucc q => y.testBit (2*q)

theorem finite (center : Bool) (y : Nat) : FinConfig (config center y) := by
  refine ⟨y+1,fun p far => ?_⟩
  have off (i : Nat) (big : y≤i) : y.testBit i=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=y))
      (Nat.pow_le_pow_of_le (by decide) big))
  cases p with
  | ofNat q =>
    cases q with
    | zero => simp at far
    | succ q => exact off _ (by change y+1<q+1 at far; omega)
  | negSucc q => exact off _ (by change y+1<q+1 at far; omega)

theorem encode_config (x : Int → Bool) (fin : FinConfig x) :
    ∃ y, config (x 0) y=x := by
  obtain ⟨W,beyond⟩ := fin
  let digit := fun i : Nat => if i%2=0 then x (.negSucc (i/2)) else x (.ofNat (i/2+1))
  let y := enc digit (2*W)
  have bit (i : Nat) : y.testBit i=digit i := by
    rw [show y=enc digit (2*W) from rfl,testBit_enc]
    by_cases small : i<2*W
    · simp [small]
    · have zero : digit i=false := by
        dsimp only [digit]
        split <;> apply beyond <;> change W<i/2+1 <;> omega
      simp [zero]
  refine ⟨y,funext fun p => ?_⟩
  cases p with
  | ofNat q =>
    cases q with
    | zero => rfl
    | succ q =>
      change y.testBit (2*q+1)=_
      rw [bit]
      simp only [digit,ite_eq_right (show (2*q+1)%2≠0 by omega),show (2*q+1)/2=q by omega]
  | negSucc q =>
    change y.testBit (2*q)=_
    rw [bit]
    simp only [digit,ite_eq_left (show (2*q)%2=0 by omega),show 2*q/2=q by omega]

theorem cone (x y : Int → Bool) (t : Nat) (p : Int)
    (same : ∀ q, p-t≤q → q≤p+t → x q=y q) : evol x t p=evol y t p := by
  induction t generalizing p with
  | zero => exact same p (by omega) (by omega)
  | succ t ih =>
    simp only [evol]
    rw [ih (p-1) (fun q a b => same q (by omega) (by omega)),
      ih p (fun q a b => same q (by omega) (by omega)),
      ih (p+1) (fun q a b => same q (by omega) (by omega))]

def Pass (b : Nat → Bool) (y h : Nat) := ∀ t, t≤h → evol (config (b 0) y) t 0=b t

theorem local_pass (b : Nat → Bool) : Local (Pass b) := by
  intro n y h bits valid t inside
  refine (cone _ _ t 0 ?_).symm.trans (valid t inside)
  intro q lo hi
  cases q with
  | ofNat d =>
    cases d with
    | zero => rfl
    | succ d =>
      change ((d+1 : Nat) : Int)≤0+(t:Int) at hi
      exact bits _ (by omega)
  | negSucc d =>
    change 0-(t:Int)≤-((d+1 : Nat) : Int) at lo
    exact bits _ (by omega)

private theorem closed_pass (b : Nat → Bool) : Closed (Pass b) :=
  fun _ _ _ le big t small => big t (Nat.le_trans small le)

theorem counts : Counts (fun n h => wtH h n) := by
  constructor
  · intro n; rfl
  · intro n h
    change wtH h n+(if n.testBit h=true then 1 else 0)=wtH h n+(n.testBit h).toNat
    cases n.testBit h <;> rfl

theorem no_config_iff_no_seed (b : Nat → Bool) :
    (¬∃ x : Int → Bool, FinConfig x ∧ ∀ t, evol x t 0=b t) ↔ NoSeed (Pass b) := by
  constructor
  · intro no y forever
    exact no ⟨config (b 0) y,finite _ _,fun t => forever t t (Nat.le_refl _)⟩
  · rintro no ⟨x,fin,trace⟩
    obtain ⟨y,eq⟩ := encode_config x fin
    have center : x 0=b 0 := trace 0
    rw [center] at eq
    exact no y (fun _ t _ => by rw [eq]; exact trace t)

theorem no_config_iff_population_horizon (b : Nat → Bool) :
    (¬∃ x : Int → Bool, FinConfig x ∧ ∀ t, evol x t 0=b t) ↔
      ∃ g : Nat → Nat, ∀ y h, Pass b y h → h<g (wtH (2*h) y) :=
  (no_config_iff_no_seed b).trans (no_seed_iff_horizon counts (closed_pass b) (local_pass b))

theorem cq01_iff_population_horizon :
    Rule30PeriodTwoCoupled.CQ01 ↔ ∃ g : Nat → Nat, ∀ y h,
      Pass Rule30PeriodTwoCoupled.altCol y h → h<g (wtH (2*h) y) :=
  Rule30PeriodTwoSideways.CQ01_iff_no_finite_alternating.trans
    (no_config_iff_population_horizon _)

#print axioms finite
#print axioms encode_config
#print axioms cone
#print axioms local_pass
#print axioms counts
#print axioms no_config_iff_no_seed
#print axioms no_config_iff_population_horizon
#print axioms cq01_iff_population_horizon
end W51.SponsorTwoSidedPopulation
