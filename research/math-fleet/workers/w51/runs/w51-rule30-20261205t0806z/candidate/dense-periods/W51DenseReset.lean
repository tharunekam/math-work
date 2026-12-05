import W51DenseGame

namespace W51.DenseReset

open W51.DenseGate W51.Word13

/-- Zero means that no legal continuation can disagree with the mask.
Otherwise the stored value is one plus the minimum time to disagreement. -/
def mark (mode : Bool) (i x : Nat) : Nat :=
  let table := if mode then 0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1222b222b222b222b222b222b222b222b222b222b222b222b222b222b222b222b1213121412131215121312141213121612131214121312151213121412131217121312141213121512131214121312161213121412131215121312141213121712131214121312151213121412131216121312141213121512131214121312171213121412131215121312141213121612131214121312151213121412131217121312141213121512131214121312161213121412131215121312141213121712131214121312151213121412131216121312141213121512131214121312173332333233323332333233323332333233323332333233323332333233323332343434443434344434343444343434443434344434343444343434443434344455545554555455555554555455545555555455545554555555545554555455556656566666565666665656665656566666565666665656666656566656565666777677767777777777767776777777777776777677777777777777767777777788887888888878888888788878788888888878888888788888887888787888889998999999999999999899999999999999989999999999999999999999999999 else 0x101010101a1010101010101910101010101010191a1010101a101019101010100002a0b2000200020002a00200020b020002a0b2000200020002a002a0020002010101d1c10101b101010101c1010101010101d1c10101b1c101c10101010101010101d1c101010101010101e1010101010101d1c1010101c101e10101010101010101d1010101b101010101c1010101010101d1010101b10101c1010101010101010101c101010101010101e101010101010101c1010101c101e10101010101010101d1010101010101010101010101010101d101010101010101010101010110121012101210121012101210121012101210121012101210121012101210123032300230323002303230023032300230323002303230023032300230323002303430043034300030343004303430003034300430343000303430043034300000545004005450000054500450545000005450040054500000545004505450000056500600505000005650065050500000565006005050000050500650505000000670060000700000067006707000000006700600007000000070067070000000087000000070000008700070700000000870000000700000007000707000000008000000009000000800000090000000080000000090000000000000900000
  (table >>> (4*(64*i+x)))%16

/-- A finite legal continuation whose last readout disagrees with the mask. -/
def Reaches (mode : Bool) : Nat → Nat → Nat → Prop
  | 0,i,x => gate i x≠prediction mode i
  | n+1,i,x => ∃ wait z : Bool, Reaches mode n (nextPhase i wait) (step (centerBit i) z x)

private def Certified (mode : Bool) (i x : Nat) : Prop :=
  (mark mode i x=1 ↔ gate i x≠prediction mode i) ∧
  (∀ wait z : Bool,
    let j := nextPhase i wait
    let y := step (centerBit i) z x
    j<15 ∧ y<64 ∧ (0<mark mode j y → 0<mark mode i x ∧ mark mode i x≤mark mode j y+1)) ∧
  (1<mark mode i x → ∃ wait z : Bool,
    let j := nextPhase i wait
    let y := step (centerBit i) z x
    mark mode i x=mark mode j y+1) ∧
  (if mode then 0<mark mode i x ∧ mark mode i x≤11 else mark mode i x≤14)

private instance (mode : Bool) (i x : Nat) : Decidable (Certified mode i x) := by
  cases mode <;> unfold Certified <;> dsimp only <;> infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem table : ∀ (mode : Bool) (i : Fin 15) (x : Fin 64), Certified mode i.val x.val :=
  by decide +kernel

private theorem certified (mode : Bool) (i x : Nat) (hi : i<15) (hx : x<64) : Certified mode i x :=
  table mode ⟨i,hi⟩ ⟨x,hx⟩

theorem lower (mode : Bool) (n i x : Nat) (hi : i<15) (hx : x<64)
    (witness : Reaches mode n i x) : 0<mark mode i x ∧ mark mode i x≤n+1 := by
  induction n generalizing i x with
  | zero =>
    have e : mark mode i x=1 := (certified mode i x hi hx).1.mpr witness
    rw [e]
    decide
  | succ n ih =>
    obtain ⟨w,z,reaches⟩ := witness
    obtain ⟨a,b,bounds⟩ := (certified mode i x hi hx).2.1 w z
    obtain ⟨pos,short⟩ := ih _ _ a b reaches
    obtain ⟨here,distance⟩ := bounds pos
    exact ⟨here,Nat.le_trans distance (Nat.succ_le_succ short)⟩

theorem attain (mode : Bool) (n i x : Nat) (hi : i<15) (hx : x<64)
    (price : mark mode i x=n+1) : Reaches mode n i x := by
  induction n generalizing i x with
  | zero => exact (certified mode i x hi hx).1.mp price
  | succ n ih =>
    have checked := certified mode i x hi hx
    have above : 1<mark mode i x := by rw [price]; omega
    obtain ⟨w,z,decreases⟩ := checked.2.2.1 above
    obtain ⟨a,b,_⟩ := checked.2.1 w z
    exact ⟨w,z,ih _ _ a b (by omega)⟩

/-- Rank zero characterizes universal agreement at every finite horizon;
each positive rank gives an attained least possible mismatch time. -/
theorem characterization (mode : Bool) (i x : Nat) (hi : i<15) (hx : x<64) :
    (mark mode i x=0 ↔ ∀ n, ¬Reaches mode n i x) ∧
    (∀ n, mark mode i x=n+1 ↔ Reaches mode n i x ∧ ∀ k, k<n → ¬Reaches mode k i x) := by
  constructor
  · constructor
    · intro zero n reaches
      have := (lower mode n i x hi hx reaches).1
      omega
    · intro none
      cases h : mark mode i x with
      | zero => rfl
      | succ k => exact False.elim (none k (attain mode k i x hi hx h))
  · intro n
    constructor
    · intro h
      refine ⟨attain mode n i x hi hx h,fun k hk reached => ?_⟩
      have := (lower mode k i x hi hx reached).2
      omega
    · rintro ⟨reached,earliest⟩
      obtain ⟨positive,small⟩ := lower mode n i x hi hx reached
      cases h : mark mode i x with
      | zero => omega
      | succ k =>
        have first := attain mode k i x hi hx h
        have hk : ¬k<n := fun lt => earliest k lt first
        omega

/-- A current state never guarantees the second mask forever. An adversary
can force its first mismatch in at most ten ticks from every state. -/
theorem secondary (i x : Nat) (hi : i<15) (hx : x<64) :
    ∃ n, n≤10 ∧ Reaches true n i x ∧ ∀ k, k<n → ¬Reaches true k i x := by
  have bounds : 0<mark true i x ∧ mark true i x≤11 := (certified true i x hi hx).2.2.2
  cases h : mark true i x with
  | zero => omega
  | succ n => exact ⟨n,by omega,((characterization true i x hi hx).2 n).mp h⟩

/-- Exact primary-mask rank at the beginning of a dense block. Values
eight and nine give the earliest possible mismatch at ticks seven and eight. -/
def blockMark (x : Nat) : Nat :=
  if x=28 ∨ x=44 ∨ x=60 then 8
  else if x=5 ∨ x=19 ∨ x=37 ∨ x=51 then 9
  else 0

private theorem block_table : ∀ x : Fin 64, mark false 0 x.val=blockMark x.val := by decide +kernel

theorem block_profile (x : Nat) (hx : x<64) :
    (blockMark x=0 ↔ ∀ n, ¬Reaches false n 0 x) ∧
    (∀ n, blockMark x=n+1 ↔ Reaches false n 0 x ∧ ∀ k, k<n → ¬Reaches false k 0 x) := by
  rw [←block_table ⟨x,hx⟩]
  exact characterization false 0 x (by decide) hx

/-- An initially permanent readout needs only one six-cell observation.
Every later gate agrees with its mask for arbitrary successive inputs. -/
theorem permanent (mode : Bool) (phase row : Nat → Nat)
    (bound : ∀ t, phase t<15) (fits : ∀ t, row t<64)
    (path : ∀ t, ∃ wait z, phase (t+1)=nextPhase (phase t) wait ∧
      row (t+1)=step (centerBit (phase t)) z (row t))
    (initial : mark mode (phase 0) (row 0)=0) : ∀ t, gate (phase t) (row t)=prediction mode (phase t) := by
  have stays (t : Nat) : mark mode (phase t) (row t)=0 := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      obtain ⟨w,z,ep,er⟩ := path t
      have h := ((certified mode (phase t) (row t) (bound t) (fits t)).2.1 w z).2.2
      rw [←ep,←er] at h
      exact Nat.eq_zero_of_not_pos (fun pos => by have := (h pos).1; omega)
  intro t
  apply Classical.byContradiction
  intro mismatch
  have yes := (certified mode (phase t) (row t) (bound t) (fits t)).1.mpr mismatch
  rw [stays t] at yes
  contradiction

#print axioms mark
#print axioms Reaches
#print axioms lower
#print axioms attain
#print axioms characterization
#print axioms secondary
#print axioms blockMark
#print axioms block_profile
#print axioms permanent
end W51.DenseReset
