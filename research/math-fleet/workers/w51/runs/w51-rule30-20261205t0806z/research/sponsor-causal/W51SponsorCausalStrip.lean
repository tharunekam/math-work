import Ruliology.CellularAutomata.Rule30SidewaysLocks
import Ruliology.CellularAutomata.Rule30GateTrapWords

/-! Exact finite-width certificates on the sponsor's public odd-tick
double-step windows. Each checked transition allows either exterior
cell independently. One actual time step of the sampled system precedes
the first observation. -/
namespace W51.SponsorCausalStrip

open Ruliology.CellularAutomata
open Rule30StripCertificates (encList seg)
open Rule30SidewaysLocks (winW winW_dstep winW_head dstep)
open Rule30GateTrapWords (Reads)
open Rule30PeriodTwoSideways (u)

def decode : Nat → Nat → List Bool
  | 0,_ => []
  | n+1,x => x.testBit 0 :: decode n (x/2)

theorem decodes (v : List Bool) : decode v.length (encList v)=v := by
  induction v with
  | nil => rfl
  | cons b l ih =>
    have low : (encList (b::l)).testBit 0=b := by
      cases b <;> simp [encList] <;> omega
    have high : encList (b::l)/2=encList l := by
      cases b <;> simp [encList] <;> omega
    change (encList (b::l)).testBit 0 :: decode l.length (encList (b::l)/2)=b::l
    rw [low,high,ih]

private theorem bound (v : List Bool) : encList v<2^v.length := by
  induction v with
  | nil => decide
  | cons b l ih =>
    change (if b then 1 else 0)+2*encList l<2^(l.length+1)
    rw [Nat.pow_succ]
    cases b <;> dsimp <;> omega

private theorem seg_len (f : Nat → Bool) (W : Nat) : (seg f W).length=W := by
  induction W generalizing f with
  | zero => rfl
  | succ w ih => change (seg (fun i => f (i+1)) w).length+1=w+1; rw [ih]

def allow : Option Nat → Nat → Bool
  | none,_ => true
  | some m,x => m.testBit x

def link (W : Nat) (A B : Option Nat) (bit : Bool) (x : Nat) : Bool :=
  if allow A x then [false,true].all fun l => [false,true].all fun r =>
    let s := dstep (decode W x) l r
    if s.headD false=bit then allow B (encList s) else true
  else true

def Span (f : Nat → Bool) (lo n : Nat) := ∀ i : Fin n, f (lo+i.val)=true

theorem join {f : Nat → Bool} {lo a b : Nat} (left : Span f lo a)
    (right : Span f (lo+a) b) : Span f lo (a+b) := by
  intro i
  by_cases earlier : i.val<a
  · exact left ⟨i.val,earlier⟩
  · have later := right ⟨i.val-a,by have := i.isLt; omega⟩
    change f (lo+a+(i.val-a))=true at later
    rwa [show lo+a+(i.val-a)=lo+i.val by omega] at later

theorem empty {W m lo n : Nat} {B : Option Nat} {b : Bool}
    (off : (m>>>lo)%2^n=0) : Span (link W (some m) B b) lo n := by
  intro i
  have same := congrArg (fun v : Nat => v.testBit i.val) off
  change ((m>>>lo)%2^n).testBit i.val=(0:Nat).testBit i.val at same
  rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and,Nat.testBit_shiftRight] at same
  have no : m.testBit (lo+i.val)=false := by simpa using same
  simp [link,allow,no]

private theorem mem_bool (b : Bool) : b∈[false,true] := by cases b <;> simp

theorem physical (V : Nat) (A B : Option Nat) (bit : Bool)
    (green : Span (link (V+1) A B bit) 0 (2^(V+1))) (R : Nat → Bool) (j : Nat)
    (old : allow A (encList (winW (V+1) R (2*j+1)))=true) (out : u R (j+1)=bit) :
    allow B (encList (winW (V+1) R (2*(j+1)+1)))=true := by
  let row := winW (V+1) R (2*j+1)
  have size : row.length=V+1 := seg_len _ _
  have cut := bound row
  rw [size] at cut
  have test := green ⟨encList row,cut⟩
  change link (V+1) A B bit (0+encList row)=true at test
  rw [Nat.zero_add,link,ite_eq_left (show allow A (encList row)=true from old)] at test
  let l := Rule30Ether.drv Rule30PeriodTwoCoupled.altCol R (2*j+1) (V+1+1)
  let r := Rule30Ether.drv Rule30PeriodTwoCoupled.altCol R (2*j+1) (V+1+2)
  have result := List.all_eq_true.mp (List.all_eq_true.mp test l (mem_bool l)) r (mem_bool r)
  have recovers := decodes row
  rw [size] at recovers
  have next : winW (V+1) R (2*(j+1)+1)=dstep row l r := by
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega]
    exact winW_dstep _ _ _ (by omega)
  change (if (dstep (decode (V+1) (encList row)) l r).headD false=bit then
    allow B (encList (dstep (decode (V+1) (encList row)) l r)) else true)=true at result
  rw [recovers,←next,winW_head] at result
  change (if u R (j+1)=bit then _ else true)=true at result
  rw [ite_eq_left out] at result
  exact result

theorem excludes (V : Nat) (word : List Bool) (masks : Nat → Option Nat)
    (start : masks 0=none) (finish : masks word.length=some 0)
    (checks : ∀ i : Fin word.length,
      Span (link (V+1) (masks i.val) (masks (i.val+1)) (word.getD i.val false)) 0 (2^(V+1)))
    (R : Nat → Bool) (s : Nat) (warm : 1≤s) : ¬Reads (u R) s word := by
  intro reads
  have alive (i : Nat) (room : i≤word.length) :
      allow (masks i) (encList (winW (V+1) R (2*(s-1+i)+1)))=true := by
    induction i with
    | zero => rw [start]; rfl
    | succ i ih =>
      have e := physical V _ _ _ (checks ⟨i,by omega⟩) R (s-1+i) (ih (by omega))
        (by rw [show s-1+i+1=s+i by omega]; exact reads i (by omega))
      simpa only [Nat.add_assoc] using e
  have last := alive word.length (Nat.le_refl _)
  rw [finish] at last
  simp [allow] at last

#print axioms decodes
#print axioms join
#print axioms empty
#print axioms physical
#print axioms excludes
end W51.SponsorCausalStrip
