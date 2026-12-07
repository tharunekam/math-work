import W51SponsorStripTorus
import W51SponsorPhysicalWords
import W51SponsorCyclicRealization

/-! Extend a right-half-line Rule 30 history through the left boundary.
Left permutivity gives one extension for all future times. For a periodic
wall this transfers the previously verified whole-line temporal classification
and the physical-history spatial bound to right backgrounds. -/
namespace W51.SponsorStripRigidity

open Ruliology.CellularAutomata
open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30StripCertificates (stripCert)
open W51.SponsorStripTorus
open W51.SponsorTemporalConfigurations (Returns signature symbol code code_determines_row)
open W51.SponsorPhysicalWords (capacity compressed_spatial_period)

/-- Columns zero and one, followed by successive reconstructions to the west.
The second component is the eastern neighbor of the first. -/
private def west {w : List Bool} (g : Background w) : Nat → Nat → Bool × Bool
  | 0, t => (g.bit t 0,g.bit t 1)
  | n+1, t =>
    let s := west g n t
    (xor (west g n (t+1)).1 (s.1 || s.2),s.1)

/-- Integer-indexed space-time extension of a right background. -/
def full {w : List Bool} (g : Background w) (t : Nat) : Int → Bool
  | .ofNat j => g.bit t j
  | .negSucc j => (west g (j+1) t).1

private theorem west_at {w : List Bool} (g : Background w) (n t : Nat) :
    full g t (-(n:Int))=(west g n t).1 := by
  cases n <;> rfl

private theorem east_at {w : List Bool} (g : Background w) (n t : Nat) :
    full g t (-(n:Int)+1)=(west g n t).2 := by
  cases n with
  | zero => rfl
  | succ n =>
    change full g t (-((n+1:Nat):Int)+1)=(west g n t).1
    rw [show -((n+1:Nat):Int)+1= -(n:Int) by omega,west_at]

private theorem invert (b c d : Bool) : rule (xor d (b||c)) b c=d := by
  cases b <;> cases c <;> cases d <;> rfl

private theorem west_step {w : List Bool} (g : Background w) (n t : Nat) :
    full g (t+1) (-(n:Int)) =
      rule (full g t (-(n:Int)-1)) (full g t (-(n:Int))) (full g t (-(n:Int)+1)) := by
  rw [show -(n:Int)-1 = -((n+1:Nat):Int) by omega,west_at,west_at,west_at,east_at]
  exact (invert _ _ _).symm

private theorem full_step {w : List Bool} (g : Background w) (t : Nat) (i : Int) :
    full g (t+1) i = rule (full g t (i-1)) (full g t i) (full g t (i+1)) := by
  cases i with
  | negSucc n => exact west_step g (n+1) t
  | ofNat n =>
    cases n with
    | zero => exact west_step g 0 t
    | succ n =>
      rw [show ((n+1:Nat):Int)-1=(n:Int) by omega,
        show ((n+1:Nat):Int)+1=((n+2:Nat):Int) by omega]
      exact g.step t n

theorem evol_full {w : List Bool} (g : Background w) (t : Nat) (i : Int) :
    evol (full g 0) t i=full g t i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change rule (evol (full g 0) t (i-1)) (evol (full g 0) t i) (evol (full g 0) t (i+1))=_
    rw [ih,ih,ih]
    exact (full_step g t i).symm

private theorem full_period {w : List Bool} (g : Background w) (t : Nat) (i : Int) :
    full g (t+w.length) i = full g t i := by
  have prior (n s : Nat) : west g n (s+w.length) = west g n s := by
    induction n generalizing s with
    | zero => exact Prod.ext (g.period s 0) (g.period s 1)
    | succ n ih =>
      simp only [west,show s+w.length+1=s+1+w.length by omega,ih]
  cases i with
  | ofNat j => exact g.period t j
  | negSucc j => exact congrArg Prod.fst (prior (j+1) t)

theorem full_returns {w : List Bool} (g : Background w) : Returns (full g 0) 0 w.length := by
  funext i
  change evol (full g 0) (0+w.length) i=full g 0 i
  rw [Nat.zero_add,evol_full]
  simpa only [Nat.zero_add] using full_period g 0 i

private theorem left_injective {a b c d : Bool} (h : rule a c d = rule b c d) : a=b := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | rfl | cases h

/-- The complete future on one right half-line determines the initial
whole-line configuration, even for a temporally aperiodic configuration. -/
theorem right_determines_row {x y : Int → Bool}
    (same : ∀ t (j : Nat), evol x t j=evol y t j) : x=y := by
  have westward (n t : Nat) (i : Int) (lower : -(n:Int)≤i) : evol x t i=evol y t i := by
    induction n generalizing t i with
    | zero =>
      have nonneg : 0≤i := by omega
      simpa only [Int.toNat_of_nonneg nonneg] using same t i.toNat
    | succ n ih =>
      by_cases inside : -(n:Int)≤i
      · exact ih t i inside
      · have neighbors := ih (t+1) (i+1) (by omega)
        change rule (evol x t (i+1-1)) (evol x t (i+1)) (evol x t (i+1+1)) =
          rule (evol y t (i+1-1)) (evol y t (i+1)) (evol y t (i+1+1)) at neighbors
        rw [show i+1-1=i by omega,ih t (i+1) (by omega),ih t (i+1+1) (by omega)] at neighbors
        exact left_injective neighbors
  funext i
  cases i with
  | ofNat j => exact same 0 j
  | negSucc j => exact westward (j+1) 0 (.negSucc j) (by omega)

/-- Arbitrary periodic right backgrounds have a unique physical whole-line
extension. The uniqueness hypothesis on a competing row only asks for its
space-time values on the original half-line. -/
theorem unique_extension {w : List Bool} (g : Background w) :
    ∃ x : Int → Bool, Returns x 0 w.length ∧
      (∀ t (j : Nat), evol x t j=g.bit t j) ∧
      ∀ y : Int → Bool, (∀ t (j : Nat), evol y t j=g.bit t j) → y=x := by
  have agrees (t j : Nat) : evol (full g 0) t j=g.bit t j := evol_full g t j
  exact ⟨full g 0,full_returns g,agrees,fun _ e => right_determines_row (fun t j => (e t j).trans (agrees t j).symm)⟩

/-- The first eastern bit at the white phases determines the right background. -/
theorem background_rigidity {w : List Bool} (positive : 0<w.length) (g h : Background w)
    (whites : ∀ i, i<w.length → w.getD i false=false → g.bit i 1 = h.bit i 1) :
    ∀ t j, g.bit t j=h.bit t j := by
  obtain ⟨x,rx,ax,_⟩ := unique_extension g
  obtain ⟨y,ry,ay,_⟩ := unique_extension h
  have equal : signature x (0+w.length) 0=signature y (0+w.length) 0 := by
    funext t
    have hi : t.val<w.length := by have := t.isLt; omega
    change symbol (evol x t.val 0) (evol x t.val 1)=symbol (evol y t.val 0) (evol y t.val 1)
    rw [ax t.val 0,ax t.val 1,ay t.val 0,ay t.val 1,g.wall _ hi,h.wall _ hi]
    cases bit : w.getD t.val false with
    | false => rw [whites t.val hi bit]
    | true => rfl
  have eq : x=y := code_determines_row positive rx ry (congrArg code equal)
  intro t j
  rw [←ax t j,←ay t j,eq]

private theorem evol_shift {x : Int → Bool} {d : Nat} (period : ∀ i : Int, x (i+d)=x i)
    (t : Nat) (i : Int) : evol x t (i+d)=evol x t i := by
  induction t generalizing i with
  | zero => exact period i
  | succ t ih =>
    change rule (evol x t (i+d-1)) (evol x t (i+d)) (evol x t (i+d+1)) =
      rule (evol x t (i-1)) (evol x t i) (evol x t (i+1))
    rw [show i+d-1=i-1+d by omega,show i+d+1=i+1+d by omega,ih,ih,ih]

/-- Apply the whole-line physical-history count to an entire one-sided
background. The bound applies starting at the wall and at every future time. -/
theorem bounded_spatial_period_of_background {w : List Bool} (positive : 0<w.length) (g : Background w) :
    ∃ d, 0<d ∧ d≤capacity w.length .free ∧ ∀ t j, g.bit t (j+d)=g.bit t j := by
  obtain ⟨x,ret,agree,_⟩ := unique_extension g
  obtain ⟨d,pos,bound,period⟩ := compressed_spatial_period positive ret
  refine ⟨d,pos,by simpa only [Nat.zero_add] using bound,?_⟩
  intro t j
  rw [←agree t (j+d),←agree t j]
  simpa only [Int.natCast_add] using evol_shift period t (j:Int)

theorem spatial_period_of_background {w : List Bool} (positive : 0<w.length) (g : Background w) :
    ∃ d, 0<d ∧ ∀ t j, g.bit t (j+d)=g.bit t j := by
  obtain ⟨d,pos,_,all⟩ := bounded_spatial_period_of_background positive g
  exact ⟨d,pos,all⟩

/-- Two distinct temporally periodic extensions of the same nonempty wall
rule out every cyclic strip certificate, even on every positive power. -/
theorem nonunique_backgrounds_obstruct {w : List Bool} (positive : 0<w.length) (g h : Background w)
    (distinct : ∃ t j, g.bit t j ≠ h.bit t j) (n K m : Nat) (width : 0<K) :
    stripCert (repeatWord w (n+1)) K m = false := by
  classical
  have witness : ∃ i, i<w.length ∧ w.getD i false=false ∧ g.bit i 1 ≠ h.bit i 1 := by
    apply Classical.byContradiction
    intro none
    have eq := background_rigidity positive g h (fun i hi white => by
      apply Classical.byContradiction
      intro different
      exact none ⟨i,hi,white,different⟩)
    obtain ⟨t,j,different⟩ := distinct
    exact different (eq t j)
  obtain ⟨i,hi,white,different⟩ := witness
  exact two_backgrounds_all_powers g h i hi white different n K m width

/-- A successful strip certificate permits at most one temporally periodic
right background for its original nonempty word. -/
theorem unique_of_certificate {w : List Bool} (positive : 0<w.length) (n K m : Nat) (width : 0<K)
    (accepted : stripCert (repeatWord w (n+1)) K m=true) (g h : Background w) :
    ∀ t j, g.bit t j = h.bit t j := by
  classical
  intro t j
  apply Classical.byContradiction
  intro difference
  have rejected := nonunique_backgrounds_obstruct positive g h ⟨t,j,difference⟩ n K m width
  rw [accepted] at rejected
  contradiction

/-- A compatible cyclic ternary observation has a bounded, directly
checkable return time. The bound is over the finite ternary state space. -/
def witness {w : List Bool} (positive : 0<w.length)
    (s : W51.SponsorTemporalConfigurations.Word (0+w.length)) : Prop :=
  (∀ t, W51.SponsorTemporalConfigurations.active (s t)=w.getD t.val false) ∧
  ∃ k : Nat, 0<k ∧ k≤3^(0+w.length) ∧
    W51.BilateralFiniteMap.iter (W51.SponsorTemporalConfigurations.turn 0 w.length positive) s k=s

private theorem active_symbol (a b : Bool) :
    W51.SponsorTemporalConfigurations.active (symbol a b)=a := by
  cases a <;> cases b <;> rfl

private theorem observe_witness {w : List Bool} (positive : 0<w.length) (g : Background w)
    {x : Int → Bool} (ret : Returns x 0 w.length)
    (agrees : ∀ t (j : Nat), evol x t j=g.bit t j) :
    witness positive (signature x (0+w.length) 0) := by
  constructor
  · intro t
    change W51.SponsorTemporalConfigurations.active (symbol (evol x t.val 0) (evol x t.val 1))=_
    rw [active_symbol,agrees t.val 0]
    exact g.wall _ (by have := t.isLt; omega)
  · exact W51.BilateralFiniteMap.local_cycle
      (W51.SponsorTemporalConfigurations.signature_chain positive ret) code _
      W51.SponsorTemporalConfigurations.code_lt W51.SponsorTemporalConfigurations.code_injective 0

private theorem realize_witness {w : List Bool} (positive : 0<w.length)
    {s : W51.SponsorTemporalConfigurations.Word (0+w.length)} (valid : witness positive s) :
    ∃ (g : Background w) (x : Int → Bool), signature x (0+w.length) 0=s ∧
      ∀ t (j : Nat), g.bit t j=evol x t j := by
  obtain ⟨visible,k,pk,_,loop⟩ := valid
  obtain ⟨x,ret,obs⟩ := (W51.SponsorCyclicRealization.exists_iff_cyclic positive s).mpr ⟨k,pk,loop⟩
  have period (t : Nat) : evol x (t+w.length)=evol x t := by
    induction t with
    | zero => exact ret
    | succ t ih =>
      rw [show t+1+w.length=t+w.length+1 by omega]
      funext i
      change rule (evol x (t+w.length) (i-1)) (evol x (t+w.length) i) (evol x (t+w.length) (i+1))=_
      rw [ih] <;> rfl
  let g : Background w := {
    bit := fun t j => evol x t j
    step := fun t j => by
      change rule (evol x t (((j+1:Nat):Int)-1)) (evol x t ((j+1:Nat):Int))
        (evol x t (((j+1:Nat):Int)+1))=_
      rw [show ((j+1:Nat):Int)-1=(j:Int) by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]
    period := fun t j => congrFun (period t) (j:Int)
    wall := fun t hi => by
      let i : Fin (0+w.length) := ⟨t,by omega⟩
      have matching := visible i
      rw [←obs] at matching
      change W51.SponsorTemporalConfigurations.active (symbol (evol x t 0) (evol x t 1))=_ at matching
      rw [active_symbol] at matching
      exact matching }
  exact ⟨g,x,obs,fun _ _ => rfl⟩

/-- Exact finite test for a temporally periodic right background to the given
wall. All data on the right range over a finite signature and a bounded
positive return time. -/
theorem background_iff_witness {w : List Bool} (positive : 0<w.length) :
    Nonempty (Background w) ↔ ∃ s, witness positive s := by
  constructor
  · rintro ⟨g⟩
    obtain ⟨x,ret,agrees,_⟩ := unique_extension g
    exact ⟨_,observe_witness positive g ret agrees⟩
  · rintro ⟨s,hs⟩
    obtain ⟨g,_,_,_⟩ := realize_witness positive hs
    exact ⟨g⟩

/-- Distinct compatible cyclic signatures disprove the original cyclic
strip criterion at any positive width, warmup, and positive multiple of
the given word. -/
theorem two_witnesses_obstruct {w : List Bool} (positive : 0<w.length)
    {s u : W51.SponsorTemporalConfigurations.Word (0+w.length)}
    (sv : witness positive s) (uv : witness positive u) (different : s≠u)
    (n K m : Nat) (width : 0<K) : stripCert (repeatWord w (n+1)) K m=false := by
  classical
  obtain ⟨g,x,gx,ag⟩ := realize_witness positive sv
  obtain ⟨h,y,hy,ah⟩ := realize_witness positive uv
  apply nonunique_backgrounds_obstruct positive g h _ n K m width
  apply Classical.byContradiction
  intro absent
  have eq : x=y := right_determines_row (fun t j => by
    rw [←ag,←ah]
    apply Classical.byContradiction
    intro neq
    exact absent ⟨t,j,neq⟩)
  subst y
  exact different (gx.symm.trans hy)

#print axioms background_iff_witness
#print axioms two_witnesses_obstruct
#print axioms evol_full
#print axioms full_returns
#print axioms right_determines_row
#print axioms unique_extension
#print axioms bounded_spatial_period_of_background
#print axioms spatial_period_of_background
#print axioms unique_of_certificate
#print axioms background_rigidity
#print axioms nonunique_backgrounds_obstruct
end W51.SponsorStripRigidity
