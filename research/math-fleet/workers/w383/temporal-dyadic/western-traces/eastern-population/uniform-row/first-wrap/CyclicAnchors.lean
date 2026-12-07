prelude
import Wrap4096
import PackedOrbit

namespace Rule30CyclicAnchors
open Rule30FirstWrap (front front_tick)
open Rule30Packed (read)
open Rule30PairSeparation (RuleLaw)

/-- A complete finite right-front word. Bit zero is the rightmost spatial site. -/
def tick (width s:Nat) : Nat := (s ^^^ ((s <<< 1) ||| (s <<< 2))) % 2^width

def walk (width:Nat) : Nat → Nat → Nat
  | 0,s=>s
  | t+1,s=>walk width t (tick width s)

private theorem read_cut (s width:Nat) (j:Int) (bound:j<(width:Int)) :
    read (s%2^width) j=read s j := by
  by_cases inside:0≤j
  · simp [Rule30Packed.read,inside,Nat.testBit_mod_two_pow,show j.toNat<width by omega]
  · simp [Rule30Packed.read,inside]

private theorem read_xor (a b:Nat) (j:Int) :
    read (a ^^^ b) j=(read a j ^^ read b j) := by
  by_cases h:0≤j <;> simp [Rule30Packed.read,h,Nat.testBit_xor]

private theorem read_or (a b:Nat) (j:Int) :
    read (a ||| b) j=(read a j || read b j) := by
  by_cases h:0≤j <;> simp [Rule30Packed.read,h,Nat.testBit_or]

theorem tick_bit (s width:Nat) (j:Int) (bound:j<(width:Int)) :
    read (tick width s) j=(read s j ^^ (read s (j-1) || read s (j-2))) := by
  unfold tick
  rw [read_cut _ _ _ bound,read_xor,read_or,Rule30Packed.read_shift,Rule30Packed.read_shift];rfl

theorem walk_add (width a b s:Nat) :
    walk width (a+b) s=walk width b (walk width a s) := by
  induction a generalizing s with
  | zero=>simp [walk]
  | succ a ih=>rw [Nat.succ_add,walk,ih];rfl

theorem actual (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (width t:Nat) (j:Int) (bound:j<(width:Int)) :
    front x j t=read (walk width t 1) j := by
  induction t generalizing j with
  | zero=>rw [walk,Rule30Packed.read_singleton];simp [front,seed]
  | succ t ih=>
    rw [walk_add]
    change front x j (t+1)=read (tick width (walk width t 1)) j
    rw [front_tick x ux,tick_bit _ _ _ bound,ih j bound,ih (j-1) (by omega),ih (j-2) (by omega)]

/-- State anchors at each block boundary with one periodic return to the initial singleton. -/
def Anchored (width D B:Nat) (stored:Nat→Nat) : Prop :=
  stored 0=1 ∧ stored B=1 ∧ ∀b:Fin B,walk width D (stored b.val)=stored (b.val+1)

theorem boundary (width D B:Nat) (stored:Nat→Nat) (h:Anchored width D B stored)
    (b:Nat) (valid:b≤B) : walk width (b*D) 1=stored b := by
  induction b with
  | zero=>simpa only [Nat.zero_mul,walk] using h.1.symm
  | succ b ih=>rw [Nat.succ_mul,walk_add,ih (by omega)];exact h.2.2 ⟨b,by omega⟩

theorem whole (width D B:Nat) (stored:Nat→Nat) (h:Anchored width D B stored)
    (q:Nat) : walk width (q*(B*D)) 1=1 := by
  induction q with
  | zero=>simp [walk]
  | succ q ih=>rw [Nat.succ_mul,walk_add,ih,boundary width D B stored h B (Nat.le_refl _),h.2.1]

theorem sample_at_anchor (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (width D B:Nat) (stored:Nat→Nat) (h:Anchored width D B stored)
    (q b s j:Nat) (block:b≤B) (site:j<width) :
    front x (j:Int) (q*(B*D)+b*D+s)=(walk width s (stored b)).testBit j := by
  rw [actual x ux seed width _ _ (by omega),walk_add _ (q*(B*D)+b*D),walk_add,
    whole width D B stored h,boundary width D B stored h b block]
  simp [Rule30Packed.read]

/-- A witnessed black odd-ray sample rules out the candidate half-size. -/
def rejected (width k delay state:Nat) : Bool :=
  (List.range k).any (fun i=>(walk width (delay+i) state).testBit (2*i+1))

theorem rejection (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (width D B k:Nat) (stored:Nat→Nat) (h:Anchored width D B stored)
    (q b delay m:Nat) (block:b≤B) (span:2*k≤width) (age:k≤m) (pos:0<m)
    (phase:m=q*(B*D)+b*D+delay) (bad:rejected width k delay (stored b)=true) :
    x (2*m) 0≠Rule30RingCount.ringRow (Rule30FirstWrap.singleWord (2*m)) (2*m) 0 := by
  intro eq
  have white:=(Rule30FirstWrap.even_character x ux seed m pos).mp eq
  simp only [rejected,List.any_eq_true,List.mem_range] at bad
  obtain ⟨i,lt,hit⟩:=bad
  have v:=sample_at_anchor x ux seed width D B stored h q b (delay+i) (2*i+1) block (by omega)
  rw [show q*(B*D)+b*D+(delay+i)=m+i by omega] at v
  have a:=(v.trans hit).symm.trans (white i (by omega))
  exact Bool.noConfusion a

end Rule30CyclicAnchors
#print axioms Rule30CyclicAnchors.tick_bit
#print axioms Rule30CyclicAnchors.actual
#print axioms Rule30CyclicAnchors.boundary
#print axioms Rule30CyclicAnchors.sample_at_anchor
#print axioms Rule30CyclicAnchors.rejection
