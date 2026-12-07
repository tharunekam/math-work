prelude
import PersistentPhases
import PairedRecords

namespace Rule30PredecessorGaps
open Rule30FirstWrap (front)
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)

/-- The unique predecessor of a singleton right-front prefix is black on that entire prefix. -/
theorem black_before (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (t k : Nat) (empty : ∀j,0<j→j≤k→front x (j:Int) (t+1)=false) :
    ∀j,j≤k→front x (j:Int) t=true := by
  intro j hi
  induction j with
  | zero=>exact Rule30FirstWrap.outer x ux seed t
  | succ j ih=>
    have zero:=empty (j+1) (by omega) hi
    rw [Rule30FirstWrap.front_tick x ux,
        show ((j+1:Nat):Int)-1=(j:Int) by omega,ih (by omega),Bool.true_or] at zero
    cases b:front x ((j+1:Nat):Int) t <;> simp_all

private theorem lift (f : Nat→Bool) (p : Nat) (per : ∀i,f (i+p)=f i) (q t : Nat) : f (t+q*p)=f t := by
  induction q with | zero=>simp | succ q ih=>rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

/-- Any agreement whose tested diagonal reaches the preceding black prefix is impossible. -/
theorem reject (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (h d : Nat) (pos : 0<d) (past : d≤h)
    (returned : ∀j,0<j→j≤2*d-1→front x (j:Int) (h+d)=false) : ¬Agrees x h := by
  let i:=d-1
  have z:=black_before x ux seed (h+i) (2*i+1) (by
    intro j hj hi
    have b:=returned j hj (by dsimp [i] at hi;omega)
    simpa only [show h+i+1=h+d by dsimp [i];omega] using b) (2*i+1) (Nat.le_refl _)
  intro eq
  have w:=((Rule30FirstWrap.even_character x ux seed h (by omega)).mp eq) i (by dsimp [i];omega)
  exact Bool.noConfusion (z.symm.trans w)

/-- The K half-sizes immediately preceding each sufficiently large multiple of 2^(2K)
are all genuine disagreements. -/
theorem periodic_gap (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (K q h d : Nat) (pos : 0<d) (within : d≤K) (past : d≤h) (eq : h+d=q*2^(2*K)) :
    ¬Agrees x h := by
  apply reject x ux seed h d pos past
  intro j hj hi
  let f:=front x (j:Int)
  have ret:=lift f (2^(2*K)) (Rule30FirstWrap.front_prefix_period x ux seed (2*K) _ (by omega)) q 0
  have origin:front x (j:Int) 0=false:=by
    simp [front,seed];omega
  rw [eq]
  exact (show front x (j:Int) (q*2^(2*K))=front x (j:Int) 0 by simpa only [Nat.zero_add,f] using ret).trans origin

/-- The exact record also supplies the gap length for any tested period. -/
theorem record_gap (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (p q h d : Nat) (pos : 0<d) (within : 2*d≤Rule30DyadicCoordinates.record x p) (past : d≤h)
    (eq : h+d=q*p) : ¬Agrees x h := by
  apply reject x ux seed h d pos past
  intro j hj hi
  let f:=front x (j:Int)
  have old (i : Nat) : f (i+p)=f i:=Rule30DyadicCoordinates.before_record x ux seed p i _ (by omega)
  have ret:=lift f p old q 0
  have origin : front x (j:Int) 0=false:=by simp [front,seed];omega
  rw [eq]
  exact (show front x (j:Int) (q*p)=front x (j:Int) 0 by simpa only [Nat.zero_add,f] using ret).trans origin

private theorem small (n : Nat) : n<2^n := by
  induction n with
  | zero=>decide
  | succ n ih=>rw [Nat.pow_succ];have p:=Nat.two_pow_pos n;omega

/-- Every sufficiently large aligned block has a full terminal interval of disagreements. -/
theorem blocks (x : Nat→Int→Bool) (ux : RuleLaw x) (seed : ∀z:Int,x 0 z=decide (z=0))
    (K q i : Nat) (hi : i<K) : ¬Agrees x ((q+1)*2^(2*K)-K+i) := by
  have bound:=small (2*K)
  have lower : 2^(2*K)≤(q+1)*2^(2*K):=by
    calc 2^(2*K)=1*2^(2*K):=(Nat.one_mul _).symm
         _≤(q+1)*2^(2*K):=Nat.mul_le_mul_right _ (by omega)
  exact periodic_gap x ux seed K (q+1) _ (K-i) (by omega) (by omega) (by omega) (by omega)

end Rule30PredecessorGaps
#print axioms Rule30PredecessorGaps.black_before
#print axioms Rule30PredecessorGaps.reject
#print axioms Rule30PredecessorGaps.periodic_gap
#print axioms Rule30PredecessorGaps.record_gap
#print axioms Rule30PredecessorGaps.blocks
