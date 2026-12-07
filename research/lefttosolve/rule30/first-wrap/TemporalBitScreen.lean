prelude
import SingletonPhaseCoordinates
import Init.Data.Nat.Bitwise.Lemmas

namespace Rule30TemporalScreen
open Rule30FirstWrap (front front_tick)
open Rule30PairSeparation (RuleLaw)

/-- Circular shift of a p-bit temporal word. Bit i is read at phase i+s. -/
def roll (w p s:Nat) :=
  ((w % 2^p) >>> s) ||| ((w % 2^s) <<< (p-s))

theorem roll_bit (w p s i:Nat) (width:s≤p) (place:i<p) :
    (roll w p s).testBit i=w.testBit ((i+s)%p) := by
  unfold roll
  rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases first:i+s<p
  · simp [Nat.mod_eq_of_lt first,show ¬p-s≤i by omega,Nat.add_comm s i,first]
  · have modulo:(i+s)%p=i+s-p:=by rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    simp [show ¬s+i<p by omega,show p-s≤i by omega,show i+s-p<s by omega,modulo,show i-(p-s)=i+s-p by omega]

def cell (table:Nat→Nat) (j:Int) := if 0≤j then table j.toNat else 0

def Valid (p width:Nat) (table:Nat→Nat) : Prop :=
  ∀ j:Fin width, (table j.val).testBit 0=decide (j.val=0) ∧
    roll (table j.val) p 1=((table j.val) ^^^
      (cell table ((j.val:Int)-1) ||| cell table ((j.val:Int)-2)))

/-- A checked circular temporal table matches every actual time at every listed site. -/
theorem realizes (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (p width:Nat) (positive:0<p) (table:Nat→Nat) (ok:Valid p width table)
    (t:Nat) (j:Int) (inTable:j<(width:Int)) :
    front x j t=(cell table j).testBit (t%p) := by
  induction t generalizing j with
  | zero=>
    rw [Nat.zero_mod]
    by_cases neg:j<0
    · simp [front,seed,cell,show ¬0≤j by omega,show j≠0 by omega]
    · let idx:Fin width:=⟨j.toNat,by omega⟩
      have initial:=(ok idx).1
      simp only [front,seed,cell,if_pos (show 0≤j by omega)]
      rw [initial]
      by_cases z:j=0 <;> simp [z,show (idx.val=0) ↔ j=0 by dsimp [idx];omega]
  | succ t ih=>
    by_cases neg:j<0
    · have void:=Rule30FirstArrival.empty_cone x ux 0 (t+1) (((t+1:Nat):Int)-j)
        (fun z lo hi=>by rw [seed];simp [show z≠0 by omega])
      simpa only [Nat.zero_add,front,cell,if_neg (show ¬0≤j by omega),Nat.zero_testBit] using void
    · let idx:Fin width:=⟨j.toNat,by omega⟩
      have clk:=congrArg (fun a:Nat=>a.testBit (t%p)) (ok idx).2
      rw [roll_bit _ _ _ _ (by omega) (Nat.mod_lt _ positive),Nat.testBit_xor,Nat.testBit_or] at clk
      have div: (t%p+1)%p=(t+1)%p := Nat.mod_add_mod t p 1
      rw [div] at clk
      have id:(idx.val:Int)=j:=by dsimp [idx];omega
      rw [id] at clk
      rw [front_tick x ux,ih j inTable,ih (j-1) (by omega),ih (j-2) (by omega)]
      simpa only [cell,if_pos (show 0≤j by omega),idx] using clk.symm

def failures (p:Nat) (table:Nat→Nat) : Nat→Nat
  | 0=>0
  | k+1=>failures p table k ||| roll (table (2*k+1)) p k

theorem failure_white (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (p width:Nat) (positive:0<p) (table:Nat→Nat) (ok:Valid p width table)
    (m k:Nat) (size:k≤p) (covered:2*k≤width)
    (white:∀i:Nat,i<k → front x ((2*i+1:Nat):Int) (m+i)=false) :
    (failures p table k).testBit (m%p)=false := by
  induction k with
  | zero=>simp [failures]
  | succ k ih=>
    have b:=realizes x ux seed p width positive table ok (m+k) ((2*k+1:Nat):Int) (by omega)
    simp only [cell,Int.natCast_nonneg,if_true,Int.toNat_natCast] at b
    have w:=(b.symm.trans (white k (by omega)))
    rw [failures,Nat.testBit_or,ih (by omega) (by omega) (fun i h=>white i (by omega)),
      roll_bit _ _ _ _ (by omega) (Nat.mod_lt _ positive),Nat.mod_add_mod,w]
    rfl

/-- Two certified residue classes cover all half-sizes with genuine first-wrap agreement.
The small half-sizes use their exact diagonal depth. -/
theorem two_classes (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (p width k:Nat) (positive:0<p) (size:k≤p) (covered:2*k≤width) (table:Nat→Nat)
    (ok:Valid p width table) (mask:failures p table k ||| (2^0 ||| 2^4)=2^p-1)
    (small:∀m:Fin k,(failures p table m.val).testBit m.val=false → m.val=0 ∨ m.val=4)
    (m:Nat) (pos:0<m) (agree:x (2*m) 0=Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*m)) (2*m) 0) :
    m%p=0 ∨ m%p=4 := by
  have white:=(Rule30FirstWrap.even_character x ux seed m pos).mp agree
  by_cases early:m<k
  · have h:=failure_white x ux seed p width positive table ok m m (by omega) (by omega) white
    have eq:m%p=m:=Nat.mod_eq_of_lt (by omega)
    rw [eq] at h ⊢
    exact small ⟨m,early⟩ h
  · have h:=failure_white x ux seed p width positive table ok m k size covered
        (fun i bound=>white i (by omega))
    have check:=congrArg (fun n:Nat=>n.testBit (m%p)) mask
    rw [Nat.testBit_or,h,Bool.false_or,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow,
      Nat.testBit_two_pow_sub_one] at check
    have bound:=Nat.mod_lt m positive
    by_cases z:m%p=0
    · exact Or.inl z
    · right
      by_cases f:m%p=4
      · exact f
      · simp [Ne.symm z,Ne.symm f,bound] at check

end Rule30TemporalScreen
#print axioms Rule30TemporalScreen.roll_bit
#print axioms Rule30TemporalScreen.realizes
#print axioms Rule30TemporalScreen.failure_white
#print axioms Rule30TemporalScreen.two_classes
