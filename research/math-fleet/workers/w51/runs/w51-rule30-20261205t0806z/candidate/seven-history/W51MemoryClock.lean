import W51MemoryForcing

/-! The shortest memory supporting a nonconstant periodic boundary drive is nine.
A white boundary tick requires that the first eastern bit be locally forced.
This models a single sufficient form of boundary information. -/

namespace W51.MemoryClock

open W51.MemoryForcing

def nextWord (n w : Nat) (b : Bool) : Nat :=
  if n=0 then 0 else w/2+2^(n-1)*b.toNat

def legal (n w : Nat) (b : Bool) : Bool := b || forced n w

def Supported (n : Nat) (history : Nat → Nat) (bits : Nat → Bool) : Prop :=
  (∀ t, history t<2^n) ∧ (∀ t, history (t+1)=nextWord n (history t) (bits t)) ∧
    ∀ t, bits t=true ∨ ForcedByCone n (history t)

private theorem legality (n : Nat) (hn : n≤9) (h : Nat → Nat) (b : Nat → Bool)
    (drive : Supported n h b) (t : Nat) : legal n (h t) (b t)=true := by
  rcases drive.2.2 t with change_|forced_
  · simp [legal,change_]
  · have k := (W51.MemoryForcing.cone_iff n (h t) hn (drive.1 t)).mp forced_
    simp [legal,k]

set_option maxRecDepth 10000 in
private theorem after_pair : ∀ (n : Fin 9) (w : Fin 256) (a b : Bool),
    w.val<2^n.val → legal n.val w.val a=true → legal n.val (nextWord n.val w.val a) b=true →
    forced n.val (nextWord n.val (nextWord n.val w.val a) b)=false := by decide +kernel

/-- From the third decision onward, a shorter supported drive is black. -/
theorem after_two (n : Nat) (hn : n≤8) (h : Nat → Nat) (b : Nat → Bool)
    (drive : Supported n h b) (t : Nat) : b (t+2)=true := by
  have bound : ∀ k : Fin 9, 2^k.val≤256 := by decide +kernel
  have wlt := Nat.lt_of_lt_of_le (drive.1 t) (bound ⟨n,by omega⟩)
  have first := legality n (by omega) h b drive t
  have second := legality n (by omega) h b drive (t+1)
  have third := legality n (by omega) h b drive (t+2)
  rw [drive.2.1 t] at second
  have no_ := after_pair ⟨n,by omega⟩ ⟨h t,wlt⟩ (b t) (b (t+1)) (drive.1 t) first second
  change forced n (nextWord n (nextWord n (h t) (b t)) (b (t+1)))=false at no_
  rw [← drive.2.1 t,← drive.2.1 (t+1)] at no_
  change (b (t+2) || forced n (h (t+2)))=true at third
  simpa only [no_,Bool.or_false] using third

theorem sharp_two : legal 8 24 true=true ∧ legal 8 (nextWord 8 24 true) false=true := by decide +kernel

def core (w : Nat) : Bool := (0xfa888080800080008000000080000000800000000000000080000000000000008000000000000000000000000000000080000000000000000000000000000000 : Nat).testBit w

private def rank (w : Nat) : Nat := (0x10101220122012233330122333301223333444444440122333346444444012233334444444455555555555555550122333344444444557755555555555501223333444444448555555555555555666666666666666666666666666666660122333344444444555555558555555566668888666666666688666668666666012233334444444455555555555555559966666666666666666666666666666677777777777777777777777777777777777777777777777777777777777777770122333344444444a55555555555555566666666666666669966666666666666777777779999999977777777877777777777aaaa777777777799777778777777 >>> (4*w))%16

private theorem rank_bounds : ∀ w : Fin 512,
    rank w.val≤10 ∧ (rank w.val=0 ↔ core w.val=true) := by decide +kernel

private theorem transition : ∀ (w : Fin 512) (b : Bool), legal 9 w.val b=true →
    (rank w.val=0 → rank (nextWord 9 w.val b)=0) ∧
    (0<rank w.val → rank (nextWord 9 w.val b)<rank w.val) := by decide +kernel

theorem core_shape (w : Nat) (hw : w<512) : core w=true ↔
    w=511 ∨ (∃ j : Fin 9, w=511-2^j.val) ∨ ∃ j : Fin 8, w=511-3*2^j.val := by
  have check : ∀ x : Fin 512, core x.val=true ↔ x.val=511 ∨
      (∃ j : Fin 9, x.val=511-2^j.val) ∨ ∃ j : Fin 8, x.val=511-3*2^j.val := by decide +kernel
  exact check ⟨w,hw⟩

/-- From the core, a white decision is legal exactly at the all-black word
and the word consisting of eight black readings followed by one white. -/
theorem core_white (w : Nat) (hw : w<512) (hc : core w=true) :
    ForcedByCone 9 w ↔ w=255 ∨ w=511 := by
  have check : ∀ x : Fin 512, core x.val=true → (forced 9 x.val=true ↔ x.val=255 ∨ x.val=511) :=
    by decide +kernel
  exact (W51.MemoryForcing.cone_iff 9 w (by decide) hw).trans (check ⟨w,hw⟩ hc)

/-- Every supported nine-memory drive reaches the invariant core within ten decisions. -/
theorem enters (h : Nat → Nat) (b : Nat → Bool) (drive : Supported 9 h b)
    (t : Nat) (ht : 10≤t) : core (h t)=true := by
  have bounded (j : Nat) : h j<512 := drive.1 j
  have decay (j : Nat) : rank (h j)+j≤10 ∨ rank (h j)=0 := by
    induction j with
    | zero => exact Or.inl (by simpa using (rank_bounds ⟨h 0,bounded 0⟩).1)
    | succ j ih =>
      obtain ⟨preserve,lower⟩ := transition ⟨h j,bounded j⟩ (b j) (legality 9 (by decide) h b drive j)
      rw [drive.2.1 j]
      by_cases finished : rank (h j)=0
      · exact Or.inr (preserve finished)
      · have k := lower (by omega)
        change rank (nextWord 9 (h j) (b j))<rank (h j) at k
        exact Or.inl (by omega)
  have hz : rank (h t)=0 := by have := decay t; omega
  exact (rank_bounds ⟨h t,bounded t⟩).2.mp hz

private def walk (n : Nat) : Nat → List Bool → Nat
  | w,[] => w
  | w,b::bs => walk n (nextWord n w b) bs

private def legalPath (n : Nat) : Nat → List Bool → Bool
  | _,[] => true
  | w,b::bs => legal n w b && legalPath n (nextWord n w b) bs

theorem sharp_ten : legalPath 9 24 [false,false,false,true,true,true,true,true,true,true]=true ∧
    core (walk 9 24 [false,false,false,true,true,true,true,true,true])=false ∧
    core (walk 9 24 [false,false,false,true,true,true,true,true,true,true])=true := by decide +kernel

def HasPeriodicDrive (n : Nat) : Prop :=
  ∃ (h : Nat → Nat) (b : Nat → Bool) (p : Nat), 0<p ∧ Supported n h b ∧
    (∀ t, b (t+p)=b t) ∧ (∃ t, b t=false) ∧ ∃ t, b t=true

private def cycleWord : Nat → Nat
  | 0 => 511
  | 1 => 255
  | 2 => 383
  | 3 => 447
  | 4 => 479
  | 5 => 495
  | 6 => 503
  | 7 => 507
  | 8 => 509
  | 9 => 510
  | _ => 511

private def cycleBit (t : Nat) := decide (t≠0)

private theorem cycleTable : ∀ j : Fin 10,
    cycleWord j.val<512 ∧ cycleWord ((j.val+1)%10)=nextWord 9 (cycleWord j.val) (cycleBit j.val) ∧
    (cycleBit j.val=true ∨ forced 9 (cycleWord j.val)=true) := by decide +kernel

theorem period_ten : HasPeriodicDrive 9 := by
  let h (t : Nat) := cycleWord (t%10)
  let b (t : Nat) := cycleBit (t%10)
  have row (t : Nat) := cycleTable ⟨t%10,by omega⟩
  refine ⟨h,b,10,by decide,⟨fun t => (row t).1,?_,?_⟩,?_,⟨0,by decide⟩,⟨1,by decide⟩⟩
  · intro t
    change cycleWord ((t+1)%10)=nextWord 9 (cycleWord (t%10)) (cycleBit (t%10))
    rw [show (t+1)%10=(t%10+1)%10 by omega]
    exact (row t).2.1
  · intro t
    rcases (row t).2.2 with black|white
    · exact Or.inl black
    · exact Or.inr ((W51.MemoryForcing.cone_iff 9 (h t) (by decide) (row t).1).mpr white)
  · intro t
    change cycleBit ((t+10)%10)=cycleBit (t%10)
    rw [show (t+10)%10=t%10 by omega]

theorem no_shorter (n : Nat) (hn : n<9) : ¬HasPeriodicDrive n := by
  rintro ⟨h,b,p,hp,drive,period,⟨t,white⟩,_⟩
  have black := after_two n (by omega) h b drive (t+p+p-2)
  rw [show t+p+p-2+2=t+p+p by omega,period (t+p),period t,white] at black
  contradiction

private def accepts (word : Nat) : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | m+1,k,w => legal 9 w (word.testBit k) && accepts word m (k+1) (nextWord 9 w (word.testBit k))

private theorem runs : ∀ (word : Fin 1024) (last : Bool),
    accepts word.val 10 0 (if last then 255 else 127)=true →
    (∀ j : Fin 9, word.val.testBit j.val=true) ∨
      (word.val.testBit 0=false ∧ ∀ j : Fin 9, word.val.testBit (j.val+1)=true) := by decide +kernel

/-- Following any white at or after core entry, nine black readings begin
immediately, or one more white occurs before those nine black readings. -/
theorem white_runs (h : Nat → Nat) (b : Nat → Bool) (drive : Supported 9 h b)
    (t : Nat) (ht : 10≤t) (white : b t=false) :
    (∀ j, j<9 → b (t+1+j)=true) ∨
      (b (t+1)=false ∧ ∀ j, j<9 → b (t+2+j)=true) := by
  have bound : h t<512 := drive.1 t
  have predicts_ : ForcedByCone 9 (h t) := by
    rcases drive.2.2 t with black|strong
    · rw [white] at black
      contradiction
    · exact strong
  have position := (core_white (h t) bound (enters h b drive t ht)).mp predicts_
  let T := t+1
  let w := W51.SevenHistory.pack b 10 T
  have wall (k : Nat) (hk : k<10) : w.testBit k=b (T+k) :=
    W51.SevenHistory.packed_value b 10 T k hk
  have consume (m k : Nat) (len : k+m≤10) : accepts w m k (h (T+k))=true := by
    induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      rw [accepts,wall k (by omega),legality 9 (by decide) h b drive (T+k),Bool.true_and,← drive.2.1 (T+k)]
      exact ih (k+1) (by omega)
  have scanned := consume 10 0 (by decide)
  change accepts w 10 0 (h (t+1))=true at scanned
  rw [drive.2.1 t,white] at scanned
  have pattern : (∀ j : Fin 9, w.testBit j.val=true) ∨
      (w.testBit 0=false ∧ ∀ j : Fin 9, w.testBit (j.val+1)=true) := by
    rcases position with p|p <;> rw [p] at scanned
    · exact runs ⟨w,W51.SevenHistory.packed_bound b 10 T⟩ false scanned
    · exact runs ⟨w,W51.SevenHistory.packed_bound b 10 T⟩ true scanned
  rcases pattern with single|⟨extra,double⟩
  · exact Or.inl (fun j hj => (wall j (by omega)).symm.trans (single ⟨j,hj⟩))
  · refine Or.inr ⟨(wall 0 (by decide)).symm.trans extra,?_⟩
    intro j hj
    have eq_ := (wall (j+1) (by omega)).symm.trans (double ⟨j,hj⟩)
    simpa only [show T+(j+1)=t+2+j by dsimp [T]; omega] using eq_

/-- Every positive period of a supported nine-memory drive containing white
is at least ten. The explicit construction in period_ten attains ten. -/
theorem period_bound (h : Nat → Nat) (b : Nat → Bool) (drive : Supported 9 h b)
    (p : Nat) (hp : 0<p) (period : ∀ t, b (t+p)=b t) (occurs : ∃ t, b t=false) : 10≤p := by
  obtain ⟨t,ht⟩ := occurs
  have shifted (k : Nat) : b (t+k*p)=false := by
    induction k with
    | zero => simpa using ht
    | succ k ih => simpa only [Nat.succ_mul,Nat.add_assoc] using (period (t+k*p)).trans ih
  let T := t+10*p
  have w : b T=false := shifted 10
  by_cases large : 10≤p
  · exact large
  · exfalso
    have soon : p-1<9 := by omega
    rcases white_runs h b drive T (by dsimp [T]; omega) w with single|⟨again,twice⟩
    · have no_ := single (p-1) soon
      rw [show T+1+(p-1)=T+p by omega,period,w] at no_
      contradiction
    · have no_ := twice (p-1) soon
      rw [show T+2+(p-1)=(T+1)+p by omega,period,again] at no_
      contradiction

#print axioms white_runs
#print axioms period_bound
#print axioms Supported
#print axioms after_two
#print axioms sharp_two
#print axioms core_shape
#print axioms core_white
#print axioms enters
#print axioms sharp_ten
#print axioms HasPeriodicDrive
#print axioms period_ten
#print axioms no_shorter
end W51.MemoryClock
