import W51SponsorCausalStrip

/-! A checked lifting of the kit's 829 sixteen-cell trap windows by
eight actual eastern cells. Transition-index tables and reachable masks
are untrusted data. Every accepted edge checks the encoded physical
successor and its membership in the next layer. -/
namespace W51.SponsorTrapLift

open Ruliology.CellularAutomata
open Rule30StripCertificates (seg encList length_seg)
open Rule30GateTrapWords (Reads)
open Rule30SidewaysLocks (winW dstep winW_head winW_dstep)
open Rule30PeriodTwoSideways (u)
open W51.SponsorCausalStrip (Span decodes)

def packed (codes : Array Nat) (j h : Nat) := codes.getD j 0 + 65536*h
def cellRow (codes : Array Nat) (j h : Nat) := W51.SponsorCausalStrip.decode 24 (packed codes j h)
def nextIndex (indices : Array Nat) (j h : Nat) := (indices.getD j 0 >>> (10*(h%4)))%1024

def edge (codes indices : Array Nat) (next : Nat → Nat) (j h : Nat) (l r : Bool) :=
  let n := encList (dstep (cellRow codes j h) l r)
  let k := nextIndex indices j h
  let v := n/65536
  decide (k<829) && decide (v<256) && (packed codes k v==n) && (next k).testBit v

def gate (codes indices : Array Nat) (before after : Nat → Nat) (bit : Bool) (j : Nat) : Bool :=
  if before j=0 ∨ (codes.getD j 0).testBit 0≠bit then true else
    (List.range 256).all fun h => !(before j).testBit h ||
      [false,true].all fun l => [false,true].all fun r => edge codes indices after j h l r

private theorem mem_bool (b : Bool) : b∈[false,true] := by cases b <;> simp

private theorem enc_append (a b : List Bool) :
    encList (a++b)=encList a+2^a.length*encList b := by
  induction a with
  | nil => simp [encList]
  | cons x xs ih =>
    simp only [List.cons_append,encList,List.length_cons,ih,Nat.pow_succ]
    rw [Nat.mul_right_comm (2^xs.length) 2 (encList b)]
    omega

private theorem enc_bound (a : List Bool) : encList a<2^a.length := by
  induction a with
  | nil => decide
  | cons x xs ih =>
    change (if x then 1 else 0)+2*encList xs<2^(xs.length+1)
    rw [Nat.pow_succ]
    cases x <;> dsimp <;> omega

private theorem seg_take (n k : Nat) (f : Nat → Bool) : (seg f (n+k)).take n=seg f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_add]
    change f 0::(seg (fun i=>f (i+1)) (n+k)).take n=f 0::seg (fun i=>f (i+1)) n
    rw [ih]

def Initial (codes : Array Nat) := ∀ q∈Rule30GateTrap.trap, ∃ j, j<829 ∧ codes.getD j 0=encList q

theorem initial (codes : Array Nat) (data : Initial codes) (R : Nat → Bool) (t : Nat)
    (trapped : Rule30GateTrap.win R t∈Rule30GateTrap.trap) :
    ∃ j h, j<829 ∧ h<256 ∧ packed codes j h=encList (winW 24 R t) := by
  let q := winW 24 R t
  have len : q.length=24 := length_seg _ _
  have low : q.take 16=Rule30GateTrap.win R t := by
    dsimp only [q,winW,Rule30GateTrap.win,Rule30Ether.rowOf]
    exact seg_take 16 8 _
  let rest := q.drop 16
  have high : encList rest<256 := by
    have b := enc_bound rest
    simpa only [rest,List.length_drop,len] using b
  obtain ⟨j,jb,matching⟩ := data _ trapped
  refine ⟨j,encList rest,jb,high,?_⟩
  have e := enc_append (q.take 16) rest
  have parts : q.take 16++rest=q := List.take_append_drop 16 q
  rw [parts,low] at e
  rw [Rule30GateTrap.win_length] at e
  change codes.getD j 0+65536*encList rest=encList q
  rw [matching]
  exact e.symm

private theorem tick (codes indices : Array Nat) (A B : Nat → Nat) (bit : Bool)
    (checked : Span (gate codes indices A B bit) 0 829)
    (R : Nat → Bool) (s j h : Nat) (jb : j<829) (hb : h<256)
    (row : packed codes j h=encList (winW 24 R (2*s+1)))
    (low : (codes.getD j 0).testBit 0=bit) (alive : (A j).testBit h=true) :
    ∃ k v, k<829 ∧ v<256 ∧ packed codes k v=encList (winW 24 R (2*(s+1)+1)) ∧ (B k).testBit v=true := by
  have current : gate codes indices A B bit j=true := by
    simpa only [Nat.zero_add] using checked ⟨j,jb⟩
  have nz : A j≠0 := by intro z; simp [z] at alive
  rw [gate,ite_eq_right (show ¬(A j=0 ∨ (codes.getD j 0).testBit 0≠bit) from fun h => h.elim nz (fun ne => ne low))] at current
  have all := List.all_eq_true.mp current h (List.mem_range.mpr hb)
  simp only [alive,Bool.not_true,Bool.false_or] at all
  let l := Rule30Ether.drv Rule30PeriodTwoCoupled.altCol R (2*s+1) 25
  let r := Rule30Ether.drv Rule30PeriodTwoCoupled.altCol R (2*s+1) 26
  have witness := List.all_eq_true.mp (List.all_eq_true.mp all l (mem_bool l)) r (mem_bool r)
  let result := encList (dstep (cellRow codes j h) l r)
  let k := nextIndex indices j h
  change (((decide (k<829) && decide (result/65536<256)) &&
    (packed codes k (result/65536)==result)) && (B k).testBit (result/65536))=true at witness
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at witness
  have full : cellRow codes j h=winW 24 R (2*s+1) := by
    have q := decodes (winW 24 R (2*s+1))
    have len : (winW 24 R (2*s+1)).length=24 := length_seg _ _
    rw [len,←row] at q
    exact q
  refine ⟨k,result/65536,witness.1.1.1,witness.1.1.2,?_,witness.2⟩
  rw [witness.1.2]
  change encList (dstep (cellRow codes j h) l r)=_
  rw [full,show 2*(s+1)+1=(2*s+1)+2 by omega,winW_dstep 24 R _ (by omega)]

private theorem encoded_head (w : List Bool) : (encList w).testBit 0=w.headD false := by
  cases w with
  | nil => rfl
  | cons x xs => cases x <;> simp [encList] <;> omega

theorem excludes (codes indices : Array Nat) (word : List Bool) (masks : Nat → Nat → Nat)
    (beginAt : Initial codes)
    (start : ∀ j h, j<829 → h<256 → (masks 0 j).testBit h=true)
    (stop : ∀ j, masks word.length j=0)
    (green : ∀ i : Fin word.length, Span (gate codes indices (masks i.val) (masks (i.val+1))
      (word.getD i.val false)) 0 829)
    (R : Nat → Bool) (s : Nat) (trapped : Rule30GateTrap.win R (2*s+1)∈Rule30GateTrap.trap) :
    ¬Reads (u R) s word := by
  intro read
  have inv (i : Nat) (room : i≤word.length) :
      ∃ j h, j<829 ∧ h<256 ∧ packed codes j h=encList (winW 24 R (2*(s+i)+1)) ∧
        (masks i j).testBit h=true := by
    induction i with
    | zero =>
      obtain ⟨j,h,jb,hb,repr⟩ := initial codes beginAt R _ trapped
      exact ⟨j,h,jb,hb,repr,start j h jb hb⟩
    | succ i ih =>
      obtain ⟨j,h,jb,hb,repr,old⟩ := ih (by omega)
      have low := congrArg (fun x : Nat => x.testBit 0) repr
      change (codes.getD j 0+65536*h).testBit 0=(encList (winW 24 R (2*(s+i)+1))).testBit 0 at low
      rw [encoded_head,winW_head] at low
      have parity : (codes.getD j 0+65536*h).testBit 0=(codes.getD j 0).testBit 0 := by
        simp only [Nat.testBit_zero]
        rw [show (codes.getD j 0+65536*h)%2=(codes.getD j 0)%2 by omega]
      rw [parity] at low
      have cur : (codes.getD j 0).testBit 0=word.getD i false := low.trans (read i (by omega))
      have n := tick codes indices _ _ _ (green ⟨i,by omega⟩) R (s+i) j h jb hb repr cur old
      simpa only [Nat.add_assoc] using n
  obtain ⟨j,h,_,_,_,bad⟩ := inv word.length (Nat.le_refl _)
  rw [stop] at bad
  simp at bad

#print axioms initial
#print axioms excludes
end W51.SponsorTrapLift
