import Ruliology.CellularAutomata.Rule30PeriodTwoWidth13

/-! The gap words 3555 and 5355 have equal duration and can encode an
arbitrary sequence of binary choices. This file establishes the real GE2
automaton run, the decoder, and finite-horizon realization by physical seeds. -/
namespace W51.SponsorGapCore

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (tr GE2 delta run run_succ iter_agree iter_succ_right testBit_F)
open Rule30ZeroBoundary.IntegerForm (F iter)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def kick (b : Bool) (r : Nat) : Bool :=
  r==0 || r==16 || r==26 || r==(if b then 10 else 6)

def wall (a : Nat → Bool) (t : Nat) := !kick (a (t/36)) (t%36)

theorem decode (a : Nat → Bool) (j : Nat) : wall a (36*j+6)=a j := by
  have q : (36*j+6)/36=j := by omega
  have r : (36*j+6)%36=6 := by omega
  unfold wall
  rw [q,r]
  cases a j <;> rfl

theorem injective (a b : Nat → Bool) (same : wall a=wall b) : a=b := by
  funext j
  simpa only [decode] using congrFun same (36*j+6)

def state (first b : Bool) (r : Nat) :=
  let e := if b then 10 else 6
  if r<e then (if first then 10 else 50)+r
  else if r<16 then (if b then 50 else 30)+(r-e)
  else if r<26 then (if b then 30 else 50)+(r-16)
  else 50+(r-26)

private theorem transition : ∀ r : Fin 36, ∀ first b c : Bool,
    let v := if r.val<35 then b else c
    let j := (r.val+1)%36
    delta 1 (state first b r.val) (j%2==0 && kick v j)=
      some (state (first && decide (r.val<35)) v j) := by decide +kernel

private theorem live (a : Nat → Bool) (t : Nat) :
    run 1 (fun s => s%2==0 && !wall a s) 10 t=
      some (state (decide (t<36)) (a (t/36)) (t%36)) := by
  induction t with
  | zero =>
    cases v : a (0/36) <;> rfl
  | succ t ih =>
    rw [run_succ,ih]
    change delta 1 (state (decide (t<36)) (a (t/36)) (t%36))
      ((t+1)%2==0 && !wall a (t+1))=_
    have table := transition ⟨t%36,Nat.mod_lt _ (by decide)⟩ (decide (t<36))
      (a (t/36)) (a ((t+1)/36))
    have source : (if t%36<35 then a (t/36) else a ((t+1)/36))=a ((t+1)/36) := by
      split
      · congr 1
        omega
      · rfl
    have first : (decide (t<36) && decide (t%36<35))=decide (t+1<36) := by
      by_cases h : t<36
      · by_cases r : t%36<35
        · rw [decide_eq_true h,decide_eq_true r,decide_eq_true (show t+1<36 by omega)] <;> rfl
        · rw [decide_eq_true h,decide_eq_false r,decide_eq_false (show ¬t+1<36 by omega)] <;> rfl
      · rw [decide_eq_false h,decide_eq_false (show ¬t+1<36 by omega)] <;> rfl
    have phase : (t%36+1)%36=(t+1)%36 := by omega
    have parity : ((t+1)%36)%2=(t+1)%2 := by omega
    simpa only [wall,Bool.not_not,source,first,phase,parity] using table

private theorem odd_table : ∀ r : Fin 36, ∀ b : Bool, r.val%2=1 → !kick b r.val=true := by
  decide +kernel

private theorem even_table : ∀ r : Fin 36, ∀ b c : Bool, r.val%2=0 →
    (!kick b r.val || !kick c ((r.val+2)%36))=true := by decide +kernel

theorem accepted (a : Nat → Bool) (m : Nat) : GE2 (wall a) m := by
  refine ⟨⟨fun _ => ?_,fun j _ => ?_,fun j _ => ?_⟩,fun t _ => ?_⟩
  · unfold wall kick
    rfl
  · exact odd_table ⟨(2*j+1)%36,Nat.mod_lt _ (by decide)⟩ _ (by change ((2*j+1)%36)%2=1; omega)
  · have h := even_table ⟨(2*j)%36,Nat.mod_lt _ (by decide)⟩
      (a ((2*j)/36)) (a ((2*j+2)/36)) (by change ((2*j)%36)%2=0; omega)
    simpa only [wall,show ((2*j)%36+2)%36=(2*j+2)%36 by omega] using h
  · rw [live]
    rfl

private theorem repeat_shift (f : Nat → Bool) (T P : Nat)
    (h : ∀ t, T≤t → f (t+P)=f t) (n t : Nat) (late : T≤t) : f (t+n*P)=f t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,h _ (by omega),ih]

theorem periodicity_reflects (a : Nat → Bool) (T P : Nat)
    (clock : ∀ t, T≤t → wall a (t+P)=wall a t) :
    ∀ j, T≤j → a (j+P)=a j := by
  intro j late
  have rep := repeat_shift (wall a) T P clock 36 (36*j+6) (by omega)
  rw [show 36*j+6+36*P=36*(j+P)+6 by rw [Nat.mul_add]; omega,decode,decode] at rep
  exact rep

private theorem xor_injective {u v : Bool} (z : Bool) (miss : u≠v) : xor u z≠xor v z := by
  cases u <;> cases v <;> cases z <;> simp_all

private theorem tip (H Y Z : Nat) (sameLow : ∀ i, i<H → Y.testBit i=Z.testBit i)
    (miss : Y.testBit H≠Z.testBit H) : tr Y H≠tr Z H := by
  induction H generalizing Y Z with
  | zero => exact miss
  | succ h ih =>
    have earlier (i : Nat) (hi : i<h) : (F Y).testBit i=(F Z).testBit i :=
      Rule30PeriodTwoWidth13.F_agree sameLow i (by omega)
    have edge : (F Y).testBit h≠(F Z).testBit h := by
      rw [testBit_F,testBit_F,sameLow h (by omega),sameLow (h-1) (by omega)]
      exact xor_injective _ miss
    have short := ih (F Y) (F Z) earlier edge
    unfold tr at short ⊢
    rw [iter_succ_right,iter_succ_right]
    exact short

theorem realizes (b : Nat → Bool) (H : Nat) :
    ∃ Y, Y<2^H ∧ ∀ t, t<H → tr Y t=b t := by
  induction H with
  | zero => exact ⟨0,by decide,fun t ht => False.elim (Nat.not_lt_zero _ ht)⟩
  | succ h ih =>
    obtain ⟨Y,size,matchY⟩ := ih
    have low (i : Nat) (hi : i<h) : (2^h+Y).testBit i=Y.testBit i := Nat.testBit_two_pow_add_gt hi Y
    have high : (2^h+Y).testBit h≠Y.testBit h := by
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow size]
      decide
    have differs := tip h (2^h+Y) Y low high
    by_cases last : tr Y h=b h
    · refine ⟨Y,by rw [Nat.pow_succ]; omega,fun t ht => ?_⟩
      by_cases eq : t=h
      · subst t
        exact last
      · exact matchY t (by omega)
    · refine ⟨2^h+Y,by rw [Nat.pow_succ]; omega,fun t ht => ?_⟩
      by_cases eq : t=h
      · subst t
        cases hr : tr Y h <;> cases hs : tr (2^h+Y) h <;> cases hb : b h <;> simp_all
      · have small : t<h := by omega
        change (iter F t (2^h+Y)).testBit 0=b t
        exact (iter_agree t h low 0 (by omega)).trans (matchY t small)

def sparse (j : Nat) := decide (j=2^j.log2)

theorem aperiodic (T P : Nat) (pos : 0<P) :
    ¬∀ t, T≤t → wall sparse (t+P)=wall sparse t := by
  intro clock
  let h := T+P+1
  let j := 2^h
  have grow : h<j := Nat.lt_two_pow_self
  have before : T≤j := by dsimp [h] at grow; omega
  have bigger : P<j := by dsimp [h] at grow; omega
  have l0 : j.log2=h := by
    apply (Nat.log2_eq_iff (show j≠0 by omega)).mpr
    exact ⟨Nat.le_refl _,by rw [Nat.pow_succ]; change j<j*2; omega⟩
  have l1 : (j+P).log2=h := by
    apply (Nat.log2_eq_iff (show j+P≠0 by omega)).mpr
    change j≤j+P ∧ j+P<2^(h+1)
    rw [Nat.pow_succ]
    change j≤j+P ∧ j+P<j*2
    omega
  have copies := periodicity_reflects sparse T P clock j before
  unfold sparse at copies
  rw [l0,l1] at copies
  change decide (j+P=j)=decide (j=j) at copies
  simp at copies
  omega

#print axioms wall
#print axioms decode
#print axioms injective
#print axioms accepted
#print axioms periodicity_reflects
#print axioms aperiodic
#print axioms realizes
end W51.SponsorGapCore
