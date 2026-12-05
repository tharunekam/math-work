import W51GateLanguage

/-! Periodic concatenations of any of 21 white bursts of length at most
six, separated by at least nine black ticks, are excluded. Each white
tick has a fixed eastern neighbor from its own finite boundary history. -/

namespace W51.BlackSeparated
open W51.Word13 W51.GateLanguage

def length (b : Nat) := (0x6db6db6b6d9246d1 >>> (3*b))%8
def bits (b : Nat) := (0x1619a714608400386200182100080000 >>> (6*b))%64
private def which (b j : Nat) := (0x28a38c209a8e30825f30c208fca20821f288207a482081c9208206a0820818820820face30826a38c20724820818820820528e3083ff30c20ffca20810820820318c30808420820108420802108420 >>> (5*(6*b+j)))%32
private def duration (u : Nat) := (0xeeeeeeeeeddddccccbba9 >>> (4*u))%16
private def driver (u : Nat) := (0x2dff37ff5ffe7fe9ffc7fd1ff87fc1ff77fcdff47fc1ff37fc5ff27fc1ff17fc1ff07fc1ff >>> (14*u))%16384
private def predicted (u : Nat) := (0x89596 : Nat).testBit u
private def masks : Nat → Nat
  | 0 => 0x444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 1 => 0x8888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 2 => 0x22200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 3 => 0x11100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 4 => 0xa808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 5 => 0x540450144410501422200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 6 => 0x510150411140504111100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 7 => 0xa202a0822280a08211100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 8 => 0x2022222220222222a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 9 => 0x1011111110111111a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 10 => 0x22a822a0822822aa202a0822280a08211100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 11 => 0x115411504114115a202a0822280a08211100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 12 => 0xa828a028882020282022222220222222a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 13 => 0x54145014441010142022222220222222a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 14 => 0x51415041114040411011111110111111a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 15 => 0xa282a082228080821011111110111111a808a0288820a02822200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 16 => 0x151405151105051540c848c8804848c8540450144410501422200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 17 => 0x454105454405054580c484c4408484c4540450144410501422200222220202228888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 18 => 0x45554554441145440486248602842486510150411140504111100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 19 => 0xa82aa22aa822a228022a822a0822822aa202a0822280a08211100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | 20 => 0x5415511554115114022a822a0822822aa202a0822280a08211100111110101118888088888080888444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
  | _ => 0

private def possible (u k x : Nat) := (masks u).testBit (64*k+x)

private theorem widths : ∀ b : Fin 21, length b.val≤6 ∧ duration b.val≤14 := by decide +kernel

private theorem begin_table : ∀ (u : Fin 21) (x : Fin 64), possible u.val 0 x.val=true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 65000000 in
private theorem transitions : ∀ (u : Fin 21) (k : Fin 14) (x : Fin 64) (z : Bool),
    k.val<duration u.val → possible u.val k.val x.val=true →
    possible u.val (k.val+1) (step ((driver u.val).testBit k.val) z x.val)=true := by decide +kernel

private theorem end_table : ∀ (u : Fin 21) (x : Fin 64), possible u.val (duration u.val) x.val=true →
    x.val.testBit 0=predicted u.val := by decide +kernel

private theorem decoded : ∀ (b : Fin 21) (j : Fin 6), j.val<length b.val → (bits b.val).testBit j.val=false →
    let u := which b.val j.val
    u<21 ∧ duration u=9+j.val ∧ (∀ k : Fin 9, (driver u).testBit k.val=true) ∧
      ∀ k : Fin 5, k.val<j.val → (driver u).testBit (9+k.val)=(bits b.val).testBit k.val := by decide +kernel

private theorem predicts (s : Nat → Int → Bool) (update : Evolves s) (A u : Nat) (hu : u<21)
    (input : ∀ k, k<duration u → s (A+k) 0=(driver u).testBit k) :
    s (A+duration u) 1=predicted u := by
  let row (k : Nat) := encode (s (A+k) 1) (s (A+k) 2) (s (A+k) 3)
    (s (A+k) 4) (s (A+k) 5) (s (A+k) 6)
  have fits (k : Nat) : row k<64 := encode_bound _ _ _ _ _ _
  have reach (k : Nat) (hk : k≤duration u) : possible u k (row k)=true := by
    induction k with
    | zero => exact begin_table ⟨u,hu⟩ ⟨row 0,fits 0⟩
    | succ k ih =>
      have cap : duration u≤14 := (widths ⟨u,hu⟩).2
      have actual : row (k+1)=step (s (A+k) 0) (s (A+k) 7) (row k) := by
        unfold row
        rw [show A+(k+1)=A+k+1 by omega,update (A+k) 1,update (A+k) 2,
          update (A+k) 3,update (A+k) 4,update (A+k) 5,update (A+k) 6]
        exact encode_step _ _ _ _ _ _ _ _
      rw [actual,input k (by omega)]
      have before : k<duration u := by omega
      exact transitions ⟨u,hu⟩ ⟨k,Nat.lt_of_lt_of_le before cap⟩ ⟨row k,fits _⟩ _ before (ih (Nat.le_of_lt before))
  have final := end_table ⟨u,hu⟩ ⟨row (duration u),fits _⟩ (reach _ (Nat.le_refl _))
  simpa only [row,first_bit] using final

/-- The predicted first-eastern color immediately before white tick j. -/
def whiteValue (b j : Nat) := predicted (which b j)

def BurstAt (s : Nat → Int → Bool) (A : Nat) (c : Int) (l w : Nat) : Prop :=
  ∀ k, k<9+l → s (A+k) c=(511+512*w).testBit k

private theorem prefix_bits : ∀ (b : Fin 21) (j : Fin 6), j.val<length b.val →
    (bits b.val).testBit j.val=false → ∀ k : Fin 14, k.val<duration (which b.val j.val) →
    (driver (which b.val j.val)).testBit k.val=(511+512*bits b.val).testBit k.val := by decide +kernel

theorem local_prediction (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int) (b j : Nat)
    (hb : b<21) (hj : j<length b) (white : (bits b).testBit j=false)
    (hist : BurstAt s A c (length b) (bits b)) :
    s (A+9+j) (c+1)=whiteValue b j := by
  let q (t : Nat) (i : Int) := s t (c+i)
  have up : Evolves q := by
    intro t i
    change s (t+1) (c+i)=xor (s t (c+(i-1))) (s t (c+i) || s t (c+(i+1)))
    rw [update t (c+i),show c+i-1=c+(i-1) by omega,show c+i+1=c+(i+1) by omega]
  have cap : length b≤6 := (widths ⟨b,hb⟩).1
  let u := which b j
  obtain ⟨hu,span,_,_⟩ := decoded ⟨b,hb⟩ ⟨j,by omega⟩ hj white
  change duration u=9+j at span
  have len : duration u≤14 := (widths ⟨u,hu⟩).2
  have input (k : Nat) (hk : k<duration u) : q (A+k) 0=(driver u).testBit k := by
    have v := prefix_bits ⟨b,hb⟩ ⟨j,by omega⟩ hj white ⟨k,by omega⟩ hk
    simpa only [q,Int.add_zero] using (hist k (by omega)).trans v.symm
  have h := predicts q up A u hu input
  change s (A+duration u) (c+1)=whiteValue b j at h
  rw [show A+duration u=A+9+j by omega] at h
  exact h

/-- Each white tick lies in a listed burst, preceded by a nine-black
suffix of its separator. Choices for different bursts may be independent. -/
def Supported (f : Nat → Bool) (N : Nat) : Prop :=
  ∀ t, N≤t → f t=false → ∃ (A b j : Nat), b<21 ∧ j<length b ∧ (bits b).testBit j=false ∧
    A+9+j=t ∧ (∀ k, k<9 → f (A+k)=true) ∧ (∀ k, k<j → f (A+9+k)=(bits b).testBit k)

private theorem contextual (f : Nat → Bool) (N : Nat) (support : Supported f N) (t : Nat)
    (ht : N≤t) (white : f t=false) : ∃ A u, u<21 ∧ A+duration u=t ∧ duration u≤14 ∧
    ∀ k, k<duration u → f (A+k)=(driver u).testBit k := by
  obtain ⟨A,b,j,hb,hj,w,endAt,start,earlierBits⟩ := support t ht white
  have bj : length b≤6 := (widths ⟨b,hb⟩).1
  let u := which b j
  obtain ⟨hu,span,ones,tail⟩ := decoded ⟨b,hb⟩ ⟨j,by omega⟩ hj w
  change duration u=9+j at span
  refine ⟨A,u,hu,by omega,(widths ⟨u,hu⟩).2,?_⟩
  intro k hk
  by_cases early : k<9
  · exact (start k early).trans (ones ⟨k,early⟩).symm
  · let i := k-9
    have low : i<j := by dsimp [i]; omega
    have ix : k=9+i := by dsimp [i]; omega
    calc
      f (A+k) = f (A+9+i) := congrArg f (by omega)
      _ = (bits b).testBit i := earlierBits i low
      _ = (driver u).testBit (9+i) := (tail ⟨i,by omega⟩ low).symm
      _ = (driver u).testBit k := congrArg (driver u).testBit ix.symm

/-- The true singleton center cannot have an eventual period while all
late white ticks are supported, even if different bursts have different
lengths, words and numbers of separating black cells. -/
theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s)
    (N : Nat) (support : Supported (fun t => s t 0) N) : ¬ EventuallyPeriodic (fun t => s t 0) := by
  intro repeated
  obtain ⟨H,p,hp,clock⟩ := repeated
  apply physical_gate_aperiodic s start update ⟨H,p,hp,clock⟩
  refine ⟨max N H+14,p,hp,?_⟩
  intro t ht
  have center : s (t+p) 0=s t 0 := clock t (by omega)
  cases bit : s t 0 with
  | true => simp [center,bit]
  | false =>
    obtain ⟨A,u,hu,endAt,cap,input⟩ := contextual _ N support t (by omega) bit
    have next (k : Nat) (hk : k<duration u) : s (A+p+k) 0=(driver u).testBit k := by
      have shifted : s (A+k+p) 0=s (A+k) 0 := clock (A+k) (by omega)
      exact (congrArg (fun a => s a 0) (show A+p+k=A+k+p by omega)).trans (shifted.trans (input k hk))
    have l := predicts s update A u hu input
    have r := predicts s update (A+p) u hu next
    rw [endAt] at l
    rw [show A+p+duration u=t+p by omega] at r
    simp [center,bit,l,r]

/-- Evolve a right half with a prescribed boundary. The low bit is the
first eastern cell, and a finite seed uses a white infinite tail. -/
def freeRow (w seed : Nat) : Nat → Nat
  | 0 => seed
  | k+1 =>
    let x := freeRow w seed k
    (((x <<< 1) ||| (w.testBit k).toNat) ^^^ (x ||| (x >>> 1)))

private def Listed (l w : Nat) : Prop := ∃ b : Fin 21, length b.val=l ∧ bits b.val=w

private instance (l w : Nat) : Decidable (Listed l w) := by unfold Listed; infer_instance

private def Fails (l w : Nat) : Prop := ∃ j : Fin 6, j.val<l ∧ w.testBit j.val=false ∧
  let drive := 511+512*w
  let y := (freeRow drive 0 (9+j.val)).testBit 0
  ((freeRow drive 3 (9+j.val)).testBit 0≠y ∨ (freeRow drive 4 (9+j.val)).testBit 0≠y)

private instance (l w : Nat) : Decidable (Fails l w) := by unfold Fails; infer_instance

set_option maxRecDepth 18000 in
set_option maxHeartbeats 25000000 in
private theorem counterexamples : ∀ (l : Fin 7) (w : Fin 64), 0<l.val → w.val<2^l.val →
    w.val.testBit 0=false → w.val.testBit (l.val-1)=false → Listed l.val w.val ∨ Fails l.val w.val :=
  by decide +kernel

/-- Every unlisted burst within length six fails the causal test on an
explicit pair of eastern seeds, zero versus three or zero versus four. -/
theorem catalogue (l w : Nat) (hl : 0<l) (cap : l≤6) (hw : w<2^l)
    (first : w.testBit 0=false) (last : w.testBit (l-1)=false) :
    (∃ b : Fin 21, length b.val=l ∧ bits b.val=w) ∨
    ∃ j, j<l ∧ w.testBit j=false ∧
      ((freeRow (511+512*w) 3 (9+j)).testBit 0≠(freeRow (511+512*w) 0 (9+j)).testBit 0 ∨
       (freeRow (511+512*w) 4 (9+j)).testBit 0≠(freeRow (511+512*w) 0 (9+j)).testBit 0) := by
  have maxWord : 2^l≤64 := Nat.pow_le_pow_right Nat.zero_lt_two cap
  rcases counterexamples ⟨l,by omega⟩ ⟨w,Nat.lt_of_lt_of_le hw maxWord⟩ hl hw first last with ok|bad
  · exact Or.inl ok
  · obtain ⟨j,h,b,outputs⟩ := bad
    exact Or.inr ⟨j.val,h,b,outputs⟩

#print axioms whiteValue
#print axioms BurstAt
#print axioms local_prediction
#print axioms freeRow
#print axioms catalogue
#print axioms length
#print axioms bits
#print axioms Supported
#print axioms excludes
end W51.BlackSeparated
