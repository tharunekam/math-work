import W51WallJumpGolden
import W51ForcedWordReduction

/-! Under a normalized alternating center, transfer the sponsor's
period-two golden and five-zero exclusions to an actual arithmetic
valuation constraint on the finite western row. The eastern exclusion
is checked at its first possible observation by the ordinary kernel.
Source comparison: WolframInstitute/Rule30PrizeKit @ 7523eff8b196afe2895f45ec5182b4565d6db7f0,
Rule30PeriodTwo.golden, Rule30PeriodTwoWidth5 and Rule30PeriodTwoOnset.
Their eastern gap alphabet is 2..5. Here every such gap after an
explicit transient is an exact valuation of the finite western state. -/
namespace W51.WallGoldenCenters

open W51.WallTwoPhaseJump W51.WallTwoPhaseValuation W51.WallJumpGolden

def Alternates (s : Nat → Int → Bool) (c : Int) := ∀ t, s t c=decide (t%2=0)
def west (s : Nat → Int → Bool) (c : Int) (t j : Nat) := s t (c-1-(j:Int))
def Short (n : Nat) := ∀ t, t%2=0 → ∃ i, i<10 ∧ signal n (t+i)=false
def Alphabet (d : Nat) := d=3 ∨ d=5 ∨ d=7 ∨ d=9

private theorem center_at {s c} (alt : Alternates s c) (t : Nat) :
    (t%2=0 → s t c=true) ∧ (t%2=1 → s t c=false) := by
  constructor
  · intro even; rw [alt t,even] <;> decide
  · intro odd; rw [alt t,odd] <;> decide

private theorem black_gate {l r : Bool} (h : false=xor l (true || r)) : l=true := by
  cases l <;> cases r <;> simp_all
private theorem west_white {l : Bool} (h : true=xor l (false || true)) : l=false := by
  cases l <;> simp_all
private theorem two_step_gate (r z q g v l : Bool)
    (a : true=xor false (false || r)) (b : q=xor false (r || z))
    (h : v=xor true (q || g)) (e : true=xor l (false || v)) : l=true := by
  cases r <;> cases q <;> cases v <;> cases l <;> simp_all

theorem western_laws (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (c : Int) (alt : Alternates s c) :
    (∀ t, t%2=0 → west s c t 0=true) ∧
    (∀ t, t%2=1 → west s c t 0=false → west s c (t+2) 0=true) := by
  constructor
  · intro t even
    have e := update t c
    rw [(center_at alt _).1 even,(center_at alt _).2 (by omega)] at e
    simpa [west] using black_gate e
  · intro t odd white
    have white' : s t (c-1)=false := by simpa [west] using white
    have a := update t c
    have b := update t (c+1)
    have h := update (t+1) (c+1)
    have e := update (t+2) c
    have center0 := (center_at alt t).2 odd
    have center1 := (center_at alt (t+1)).1 (by omega)
    have center2 := (center_at alt (t+2)).2 (by omega)
    have center3 := (center_at alt (t+3)).1 (by omega)
    rw [center0,center1,white'] at a
    rw [show c+1-1=c by omega,center0] at b
    rw [show c+1-1=c by omega,center1] at h
    rw [center2,center3] at e
    simpa [west] using two_step_gate _ _ _ _ _ _ a b h e

private theorem east_five (x : Fin 512) :
    ∃ j : Fin 5, (W51.SevenHistory.east 170 x.val (2*j.val)).testBit 0=true := by
  revert x
  decide +kernel

private theorem bits : ∀ j : Fin 8, (170:Nat).testBit j.val=decide (j.val%2=1) := by decide +kernel

/-- From any black phase of a physical alternating center, a white
western neighbor occurs at one of the following five white phases. -/
theorem five_phases (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (c : Int) (alt : Alternates s c) (t : Nat) (even : t%2=0) :
    ∃ i, i<10 ∧ west s c (t+i) 0=false := by
  let A := t+1
  let f (j : Nat) := s A (c+((j+1:Nat):Int))
  let x := W51.SevenHistory.pack f 9 0
  have wall (j : Nat) (hj : j<8) : (170:Nat).testBit j=s (A+j) c := by
    rw [alt (A+j)]
    have eq : (j%2=1) ↔ (A+j)%2=0 := by dsimp only [A]; omega
    exact (bits ⟨j,hj⟩).trans (by simp only [eq])
  have seed (j : Nat) (hj : j≤8) : x.testBit j=f j := by
    simpa only [Nat.zero_add] using W51.SevenHistory.packed_value f 9 0 j (by omega)
  obtain ⟨j,on⟩ := east_five ⟨x,W51.SevenHistory.packed_bound f 9 0⟩
  have lt := j.isLt
  have tr := W51.SevenHistory.transfer s update A c 8 170 x wall seed (2*j.val) 0 (by omega)
  change (W51.SevenHistory.east 170 x (2*j.val)).testBit 0=s (A+2*j.val) (c+1) at tr
  have east := tr.symm.trans on
  have e := update (A+2*j.val) c
  rw [(center_at alt _).2 (by dsimp only [A]; omega),
    (center_at alt _).1 (by dsimp only [A]; omega),east] at e
  refine ⟨1+2*j.val,by omega,?_⟩
  rw [show t+(1+2*j.val)=A+2*j.val by dsimp only [A]; omega]
  simpa [west] using west_white e

theorem integer_model (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (c : Int) (alt : Alternates s c) (finite : W51.IsolatedDriver.FiniteRow (west s c)) :
    ∃ n, Safe n ∧ Golden n ∧ Short n := by
  obtain ⟨black,gold⟩ := western_laws s update c alt
  have model : W51.ForcedHalf.Evolves (fun _ => false) (west s c) := by
    constructor
    · intro t
      have e := update t (c-1)
      rw [show c-1+1=c by omega] at e
      have same : (s t (c-1) || s t c)=(s t (c-1) || false) := by
        by_cases even : t%2=0
        · have first : s t (c-1)=true := by simpa [west] using black t even
          rw [first] <;> rfl
        · rw [(center_at alt t).2 (by omega)]
      rw [same] at e
      simpa [west] using e
    · intro t j
      have e := update t (c-1-((j+1:Nat):Int))
      rw [show c-1-((j+1:Nat):Int)-1=c-1-((j+2:Nat):Int) by omega,
        show c-1-((j+1:Nat):Int)+1=c-1-(j:Int) by omega] at e
      simpa [west] using e
  obtain ⟨n,eq⟩ := W51.ForcedWordReduction.represents _ _ finite model
  have point (t : Nat) : west s c t 0=signal n t := eq t 0
  refine ⟨n,fun t he => (point t).symm.trans (black t he),?_,?_⟩
  · intro t odd white
    exact (point _).symm.trans (gold t odd ((point _).trans white))
  · intro t he
    obtain ⟨i,small,white⟩ := five_phases s update c alt t he
    exact ⟨i,small,(point _).symm.trans white⟩

theorem short_tail (n : Nat) (safe : Safe n) (small : Short n) : Short (jump n) := by
  intro t even
  have odd := ((step_iff n).mp safe).1.2
  obtain ⟨i,room,white⟩ := small (depth n+1+t) (by omega)
  exact ⟨i,room,by rw [jump_signal,←Nat.add_assoc]; exact white⟩

theorem stationary_alphabet (n : Nat) (safe : Safe n) (small : Short n) (off : Stationary n) :
    Alphabet (depth n) := by
  have live := ((step_iff n).mp safe).1
  obtain ⟨before,_⟩ := first_change n (depth n) live.1 (depth_exact n live.1).1 (depth_exact n live.1).2
  obtain ⟨i,room,white⟩ := small 0 (by decide)
  rw [Nat.zero_add] at white
  have limit : depth n≤i := by
    apply Classical.byContradiction
    intro bad
    have e := before i (by omega)
    change signal n i=expected n i at e
    rw [white,show expected n i=true by unfold expected; rw [off] <;> rfl] at e
    contradiction
  have lower := minimum_depth n safe
  have odd := live.2
  unfold Alphabet
  omega

theorem bounded_return (n : Nat) (safe : Safe n) (gold : Golden n) (small : Short n)
    (off : Stationary n) : ∀ k, 0<iter n k ∧ (iter n k).testBit 1=false ∧ Alphabet (clock (iter n k)) := by
  intro k
  induction k generalizing n with
  | zero =>
    have m : depth n=clock n := by unfold depth clock marker; rw [off] <;> rfl
    exact ⟨((step_iff n).mp safe).1.1,off,m ▸ stationary_alphabet n safe small off⟩
  | succ k ih =>
    have same : jump n=advance n := by unfold jump advance depth clock marker; rw [off] <;> rfl
    have tail := tail_conditions n safe gold
    change 0<iter (advance n) k ∧ _
    rw [←same]
    exact ih (jump n) tail.1 tail.2 (short_tail n safe small) (stationary_persists n safe gold off)

theorem alternating_forces_return (s : Nat → Int → Bool) (update : W51.SevenHistory.Evolves s)
    (c : Int) (alt : Alternates s c) (finite : W51.IsolatedDriver.FiniteRow (west s c)) :
    ∃ seed, ∀ k, 0<iter seed k ∧ (iter seed k).testBit 1=false ∧ Alphabet (clock (iter seed k)) := by
  obtain ⟨n,safe,gold,small⟩ := integer_model s update c alt finite
  obtain ⟨i,_,off⟩ := stationary_by n (n.log2+9) safe gold (by omega)
  have recur (k m : Nat) (good : Safe m) (bound : Short m) : Short (chain m k) := by
    induction k generalizing m with
    | zero => exact bound
    | succ k ih => exact ih (jump m) ((step_iff m).mp good).2 (short_tail m good bound)
  have atI := chain_conditions n safe gold i
  exact ⟨chain n i,bounded_return _ atI.1 atI.2 (recur i n safe small) off⟩

#print axioms western_laws
#print axioms five_phases
#print axioms integer_model
#print axioms short_tail
#print axioms stationary_alphabet
#print axioms bounded_return
#print axioms alternating_forces_return
end W51.WallGoldenCenters
