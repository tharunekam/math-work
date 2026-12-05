prelude
import PackedOrbit

/-! Finite autonomous left-edge certificate for two separated black pairs. -/
namespace Rule30EdgeMarkers
open Rule30Packed

def rows : Array Nat := #[1,7,19,123,275,1915,4627,32379,67347,463739,1276435,8001147,18245395,124220283,309475859,2134808187,59107091,160985979,1037646355,144676475,1002563347,281310075,1927100947,1015780987,263317267,557085563,1739405843,1900779131,921822995,607417211,2091727379,256611963,586278675,1815376763,1286421011,1867224699,1123149587,1278505851,1823291923,1330353787,1660020499]
def row (s : Nat) := rows.getD s 0
def slot (t : Nat) := if t<33 then t else 33+(t-33)%8
def step (s : Nat) := if s=40 then 33 else s+1

theorem slot_bound (t : Nat) : slot t<41 := by unfold slot; split <;> omega

theorem next_slot (t : Nat) : slot (t+1)=step (slot t) := by
  by_cases early : t<32
  · simp [slot,step,show t+1<33 by omega,show t<33 by omega,show t≠40 by omega]
  by_cases border : t=32
  · subst t
    decide
  have late : ¬t<33 := by omega
  have later : ¬t+1<33 := by omega
  simp only [slot,step,if_neg late,if_neg later]
  split <;> omega

set_option maxRecDepth 4096 in
theorem finite_orbit : ∀ s : Fin 41, next (row s.val) % 2^31 = row (step s.val) := by decide

theorem same_low {x y w : Nat} (h : ∀i, i<w → x.testBit i=y.testBit i)
    (i : Nat) (hi : i<w) : (next x).testBit i=(next y).testBit i := by
  simp only [next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [h (i-2) (by omega),h (i-1) (by omega),h i hi]

theorem low_bits (t : Nat) : ∀ i, i<31 → (packed t).testBit i=(row (slot t)).testBit i := by
  induction t with
  | zero => intro i hi; rfl
  | succ t ih =>
    intro i hi
    have modBit := congrArg (fun v : Nat => v.testBit i) (finite_orbit ⟨slot t,slot_bound t⟩)
    change ((next (row (slot t)))%2^31).testBit i=(row (step (slot t))).testBit i at modBit
    simp only [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and] at modBit
    rw [next_slot]
    exact (same_low ih i hi).trans modBit

def first (p : Nat) := (#[26,18,26,21,20,26,25,22] : Array Nat).getD p 0
def second (p : Nat) := (#[29,26,29,22,26,29,26,29] : Array Nat).getD p 0

set_option maxRecDepth 4096 in
theorem finite_marks : ∀ p : Fin 8,
    18≤first p.val ∧ first p.val<second p.val ∧ 22≤second p.val ∧ second p.val<30 ∧
    (row (33+p.val)).testBit (first p.val)=true ∧
    (row (33+p.val)).testBit (first p.val+1)=true ∧
    (row (33+p.val)).testBit (second p.val)=true ∧
    (row (33+p.val)).testBit (second p.val+1)=true := by decide

theorem packed_marks (t : Nat) (ht : 33≤t) :
    ∃j k, 18≤j ∧ j<k ∧ 22≤k ∧ k<30 ∧ (packed t).testBit j=true ∧
    (packed t).testBit (j+1)=true ∧ (packed t).testBit k=true ∧
    (packed t).testBit (k+1)=true := by
  let p := (t-33)%8
  have m := finite_marks ⟨p,Nat.mod_lt _ (by decide)⟩
  obtain ⟨hj,hd,lo,hk,p₁,p₂,p₃,p₄⟩ := m
  change 18≤first p at hj
  change first p<second p at hd
  change second p<30 at hk
  have eq : slot t = 33+p := if_neg (by omega)
  refine ⟨first p,second p,hj,hd,lo,hk,?_,?_,?_,?_⟩
  · rw [low_bits t _ (by omega),eq]; exact p₁
  · rw [low_bits t _ (by omega),eq]; exact p₂
  · rw [low_bits t _ (by omega),eq]; exact p₃
  · rw [low_bits t _ (by omega),eq]; exact p₄

/-- For the genuine single-seed spacetime, the same two pairs occur at
left-moving-frame offsets between 18 and 30 at every time at least 33. -/
theorem orbit_marks (x : Nat → Int → Bool) (seed : ∀i, x 0 i=decide (i=0))
    (u : ∀t i, x (t+1) i=(x t (i-1) ^^ (x t i || x t (i+1))))
    (t : Nat) (ht : 33≤t) :
    ∃j k : Nat, 18≤j ∧ j<k ∧ 22≤k ∧ k<30 ∧ x t ((j:Int)-(t:Int))=true ∧
    x t ((j:Int)+1-(t:Int))=true ∧ x t ((k:Int)-(t:Int))=true ∧
    x t ((k:Int)+1-(t:Int))=true := by
  have bridge (i : Nat) : (packed t).testBit i=x t ((i:Int)-(t:Int)) := by
    have e := orbit_correct x seed u t ((i:Int)-(t:Int))
    rw [show ((i:Int)-(t:Int))+(t:Int)=(i:Int) by omega] at e
    simpa [Rule30Packed.read] using e
  obtain ⟨j,k,hj,hd,lo,hk,p₁,p₂,p₃,p₄⟩ := packed_marks t ht
  refine ⟨j,k,hj,hd,lo,hk,(bridge j).symm.trans p₁,?_,(bridge k).symm.trans p₃,?_⟩
  · exact (bridge (j+1)).symm.trans p₂
  · exact (bridge (k+1)).symm.trans p₄

end Rule30EdgeMarkers
#print axioms Rule30EdgeMarkers.finite_orbit
#print axioms Rule30EdgeMarkers.low_bits
#print axioms Rule30EdgeMarkers.finite_marks
#print axioms Rule30EdgeMarkers.orbit_marks
