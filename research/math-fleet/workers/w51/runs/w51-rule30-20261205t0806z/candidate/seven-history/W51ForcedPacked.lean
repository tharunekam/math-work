import W51ForcedHalf
import W51SevenHistory

/-! A compact certificate for abstract western halves of width 64.
For a period-eight driver with one white phase, agreement with the
black-time law at ages below 64 leaves exactly eight free observations.
Each certificate row supplies its finite initial condition, its complete
64-tick trace, and a physical violation by age 80. -/
namespace W51.ForcedPacked
open W51.ForcedHalf

def driver (phase t : Nat) := decide (t%8≠phase)

def target (phase code t : Nat) :=
  if driver phase t then !driver phase (t+1) else code.testBit (t/8)

private def push (x : Nat) (b : Bool) := 2*x+b.toNat

private theorem low (x : Nat) (b : Bool) : (push x b).testBit 0=b := by
  rw [Nat.testBit_zero]
  cases b <;> simp [push,Bool.toNat,Nat.add_mod]

private theorem higher (x : Nat) (b : Bool) (j : Nat) : (push x b).testBit (j+1)=x.testBit j := by
  rw [Nat.testBit_succ]
  have q : push x b/2=x := by
    cases b with
    | false => change (2*x+0)/2=x; omega
    | true => change (2*x+1)/2=x; omega
  rw [q]

def tick (w : Bool) (x : Nat) := (x >>> 1) ^^^ (x ||| push x w)

def rows (w : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => tick (w t) (rows w x t)

def cells (w : Nat → Bool) (x t j : Nat) := (rows w x t).testBit j

theorem physical (w : Nat → Bool) (x : Nat) : Evolves w (cells w x) := by
  constructor
  · intro t
    let r := rows w x t
    change ((r >>> 1) ^^^ (r ||| push r (w t))).testBit 0=_
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,low] <;> rfl
  · intro t j
    let r := rows w x t
    change ((r >>> 1) ^^^ (r ||| push r (w t))).testBit (j+1)=_
    rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,higher,show 1+(j+1)=j+2 by omega] <;> rfl

def scan (w : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,t,x => push (scan w n (t+1) (tick (w t) x)) (x.testBit 0)

private theorem scan_from (w : Nat → Bool) (x n t : Nat) :
    scan w n t (rows w x t)=W51.SevenHistory.pack (fun u => cells w x u 0) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    change push (scan w n (t+1) (rows w x (t+1))) ((rows w x t).testBit 0)=
      push (W51.SevenHistory.pack (fun u => cells w x u 0) n (t+1)) ((rows w x t).testBit 0)
    rw [ih]

theorem scan_value (w : Nat → Bool) (x n t : Nat) (ht : t<n) :
    (scan w n 0 x).testBit t=cells w x t 0 := by
  have atZero := scan_from w x n 0
  change scan w n 0 x=_ at atZero
  rw [atZero]
  simpa only [Nat.zero_add] using W51.SevenHistory.packed_value (fun u => cells w x u 0) n 0 t ht

def Accepts (phase code x : Nat) : Prop :=
  let trace := scan (driver phase) 81 0 x
  trace%2^64=W51.SevenHistory.pack (target phase code) 64 0 ∧
  ∃ t : Fin 81, driver phase t.val=true ∧ trace.testBit t.val=driver phase (t.val+1)

def Witnessed (phase code x t : Nat) : Prop :=
  let trace := scan (driver phase) 81 0 x
  trace%2^64=W51.SevenHistory.pack (target phase code) 64 0 ∧
  t<81 ∧ driver phase t=true ∧ trace.testBit t=driver phase (t+1)

instance (phase code x t : Nat) : Decidable (Witnessed phase code x t) := by
  unfold Witnessed
  infer_instance

theorem accepts_of_witness (phase code x t : Nat) (h : Witnessed phase code x t) :
    Accepts phase code x := ⟨h.1,⟨t,h.2.1⟩,h.2.2⟩

/-- A clean finite table with 256 rows covers every width-64 initial
condition for this phase, including rows whose high bits are all white. -/
theorem of_table (phase : Nat) (table : ∀ c : Fin 256, ∃ x, x<2^64 ∧ Accepts phase c.val x)
    (X : Nat → Nat → Bool) (ex : Evolves (driver phase) X)
    (finite : ∀ j, 64≤j → X 0 j=false) :
    ∃ t, t≤80 ∧ driver phase t=true ∧ X t 0=driver phase (t+1) := by
  classical
  apply Classical.byContradiction
  intro no
  let w := driver phase
  let f (i : Nat) := X (phase+8*i) 0
  let c := W51.SevenHistory.pack f 8 0
  have hc : c<256 := W51.SevenHistory.packed_bound f 8 0
  obtain ⟨x,width,cert⟩ := table ⟨c,hc⟩
  let tr := scan w 81 0 x
  change tr%2^64=W51.SevenHistory.pack (target phase c) 64 0 ∧
    ∃ t : Fin 81, w t.val=true ∧ tr.testBit t.val=w (t.val+1) at cert
  have agrees (t : Nat) (ht : t<64) : X t 0=cells w x t 0 := by
    have e := congrArg (fun n : Nat => n.testBit t) cert.1
    change (tr%2^64).testBit t=(W51.SevenHistory.pack (target phase c) 64 0).testBit t at e
    rw [Nat.testBit_mod_two_pow,decide_eq_true ht,Bool.true_and,
      W51.SevenHistory.packed_value _ _ _ _ ht,Nat.zero_add] at e
    change (scan w 81 0 x).testBit t=target phase c t at e
    rw [scan_value _ _ _ _ (by omega)] at e
    rw [e]
    cases on : driver phase t with
    | true =>
      have ne : X t 0≠driver phase (t+1) := fun eq => no ⟨t,by omega,on,eq⟩
      simp only [target,on,if_true]
      cases h : X t 0 <;> cases k : driver phase (t+1) <;> simp_all
    | false =>
      have res : t%8=phase := by
        change decide (t%8≠phase)=false at on
        simpa using on
      have bound : t/8<8 := by omega
      have phaseHit : phase+8*(t/8)=t := by
        have eq := Nat.mod_add_div t 8
        omega
      simp only [target,on,Bool.false_eq_true,if_false]
      have val := W51.SevenHistory.packed_value f 8 0 (t/8) bound
      change c.testBit (t/8)=f (0+t/8) at val
      simpa only [Nat.zero_add,f,phaseHit] using val.symm
  have initial (j : Nat) : X 0 j=cells w x 0 j := by
    by_cases small : j<64
    · apply Classical.byContradiction
      intro bad
      obtain ⟨d,le,first⟩ := first_of_mismatch (X 0) (cells w x 0) j bad
      have diff := (first_observation ex (physical w x) d 0 first).2
      exact diff (by simpa only [Nat.zero_add] using agrees d (by omega))
    · rw [finite j (by omega)]
      change false=x.testBit j
      have power : (2:Nat)^64≤2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le width power)).symm
  have equal (t j : Nat) : X t j=cells w x t j := by
    induction t generalizing j with
    | zero => exact initial j
    | succ t ih =>
      cases j with
      | zero => rw [ex.1,(physical w x).1,ih 0,ih 1]
      | succ j => rw [ex.2,(physical w x).2,ih j,ih (j+1),ih (j+2)]
  obtain ⟨t,lit,hit⟩ := cert.2
  have size := t.isLt
  apply no
  refine ⟨t.val,by omega,lit,?_⟩
  exact (equal _ _).trans ((scan_value w x 81 t.val size).symm.trans hit)

#print axioms physical
#print axioms scan_value
#print axioms accepts_of_witness
#print axioms of_table
end W51.ForcedPacked
