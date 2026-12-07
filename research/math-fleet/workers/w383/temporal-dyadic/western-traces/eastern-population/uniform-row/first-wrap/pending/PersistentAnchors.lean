prelude
import AlignedSection
import DiagonalOrigin

namespace Rule30PersistentAnchors
open Rule30PairSeparation (RuleLaw)
open Rule30DiagonalReturn (Profile odd even profile same step run newOdd newEven)
open Rule30DiagonalOrigin (initial)
open Rule30AlignedSection (gate pass_iff)

def alternate : Nat→Bool
  | 0=>true
  | i+1=> !alternate i

def phaseFour : Profile := (fun _=>false,alternate)

private theorem fourth_cell (i : Nat) :
    (run 4 phaseFour).1 i=false ∧ (run 4 phaseFour).2 i=decide (i=0) := by
  match i with
  | 0=>decide
  | 1=>decide
  | 2=>decide
  | 3=>decide
  | i+4=>cases h:alternate i <;> simp [run,step,newOdd,newEven,phaseFour,alternate,h]

theorem fourth : run 4 phaseFour=initial := by
  apply Prod.ext
  · funext i;exact (fourth_cell i).1
  · funext i;exact (fourth_cell i).2

private theorem undo (k d : Nat) (p q : Profile)
    (h:same k (run d p) (run d q)) : same k p q := by
  induction d generalizing p q with
  | zero=>exact h
  | succ d ih=>exact Rule30DiagonalOrigin.inverse_local k p q (ih (step p) (step q) h)

/-- The actual singleton's complete profile at half-size four is the alternating
second track at every spatial site, including sites beyond the original finite ring test. -/
theorem actual_four (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (i:Nat) : odd x 3 i=false ∧ even x 3 i=alternate i := by
  have h:same i (run 4 (profile x 3)) (run 4 phaseFour):=by
    rw [Rule30DiagonalOrigin.to_origin x ux seed 3,fourth]
    intro j _;exact ⟨rfl,rfl⟩
  exact undo i 4 _ _ h i (Nat.le_refl _)

private theorem ret (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (k:Nat) : same k (profile x (2^(2*k))) (profile x 0) := by
  intro i hi
  constructor
  · unfold profile odd
    rw [Nat.zero_add,show 2^(2*k)+i=i+2^(2*k) by omega]
    apply Rule30FirstWrap.front_prefix_period x ux seed (2*k)
    omega
  · unfold profile even
    rw [Nat.zero_add,show 2^(2*k)+i=i+2^(2*k) by omega]
    apply Rule30FirstWrap.front_prefix_period x ux seed (2*k)
    omega

theorem origin_gate (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (k:Nat) : gate x (2^(2*k)-1) k=true := by
  let P:=2^(2*k)
  have pos:0<P:=Nat.two_pow_pos _
  have h:=Rule30DiagonalReturn.locality k 1 _ _ (ret x ux seed k)
  change same k (step (profile x P)) (step (profile x 0)) at h
  rw [show P=P-1+1 by omega,Rule30DiagonalReturn.backward x ux seed,Rule30DiagonalOrigin.origin x ux seed] at h
  exact (pass_iff _ _ _).mpr (fun i hi=>(h i hi).1)

private theorem repeat_gate (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (k a q:Nat) : gate x (a+q*2^(2*k)) k=gate x a k := by
  induction q with
  | zero=>simp
  | succ q ih=>rw [Nat.succ_mul,←Nat.add_assoc,Rule30AlignedSection.period x ux seed,ih]

/-- At every fixed spatial width, an arithmetic progression of true candidate
pairs four half-sizes apart survives the actual singleton gate. -/
theorem paired_phases (x:Nat→Int→Bool) (ux:RuleLaw x) (seed:∀z:Int,x 0 z=decide (z=0))
    (k q:Nat) : let m:=2^(2*k)-1+q*2^(2*k)
    gate x m k=true ∧ gate x (m+4) k=true := by
  dsimp only
  constructor
  · rw [repeat_gate x ux seed,origin_gate x ux seed]
  · have pos:=Nat.two_pow_pos (2*k)
    have eq:2^(2*k)-1+q*2^(2*k)+4=3+(q+1)*2^(2*k):=by rw [Nat.succ_mul];omega
    rw [eq,repeat_gate x ux seed]
    exact (pass_iff _ _ _).mpr (fun i _=>(actual_four x ux seed i).1)

end Rule30PersistentAnchors
#print axioms Rule30PersistentAnchors.fourth
#print axioms Rule30PersistentAnchors.actual_four
#print axioms Rule30PersistentAnchors.origin_gate
#print axioms Rule30PersistentAnchors.paired_phases
