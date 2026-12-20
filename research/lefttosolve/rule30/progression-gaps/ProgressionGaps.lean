prelude
import PredecessorGaps
import Init.Data.AC

namespace Rule30ProgressionGaps
open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)

/-- An odd step visits zero modulo every power of two within one cycle. -/
theorem odd_lift (a u n : Nat) :
    ∃ j q : Nat, j < 2^n ∧ a + j*(2*u+1) = q*2^n := by
  induction n with
  | zero => exact ⟨0,a,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨j,q,jlt,eq⟩ := ih
    have split := Nat.mod_add_div q 2
    have rem := Nat.mod_lt q (by decide : 0<2)
    by_cases even : q%2=0
    · have qe : q=(q/2)*2 := by omega
      refine ⟨j,q/2,?_,?_⟩
      · rw [Nat.pow_succ]
        omega
      · calc
          a+j*(2*u+1) = q*2^n := eq
          _ = ((q/2)*2)*2^n := congrArg (fun z=>z*2^n) qe
          _ = (q/2)*2^(n+1) := by rw [Nat.pow_succ]; ac_rfl
    · have qe : q+(2*u+1)=(q/2+u+1)*2 := by omega
      refine ⟨j+2^n,q/2+u+1,?_,?_⟩
      · rw [Nat.pow_succ]
        omega
      · calc
          a+(j+2^n)*(2*u+1) = q*2^n+(2*u+1)*2^n := by
            rw [Nat.add_mul,←Nat.add_assoc,eq,Nat.mul_comm (2^n) (2*u+1)]
          _ = (q+(2*u+1))*2^n := (Nat.add_mul _ _ _).symm
          _ = ((q/2+u+1)*2)*2^n := congrArg (fun z=>z*2^n) qe
          _ = (q/2+u+1)*2^(n+1) := by rw [Nat.pow_succ]; ac_rfl

private theorem power_lift (f : Nat→Bool) (p : Nat) (per : ∀i,f (i+p)=f i) (q t : Nat) :
    f (t+q*p)=f t := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,←Nat.add_assoc,per,ih]

/-- For t within the indicated range, the residue -t excludes actual
first-wrap agreement. The odd column 2t-1 is already enough. -/
theorem reject_residue (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0))
    (h t K q : Nat) (pos : 0<t) (within : t≤K) (past : t≤h)
    (eq : h+t=q*2^(2*K-1)) : ¬Agrees x h := by
  apply Rule30PredecessorGaps.reject x ux seed h t pos past
  intro j hj hi
  let f := Rule30FirstWrap.front x (j:Int)
  have per := Rule30FirstWrap.front_prefix_period x ux seed (2*K-1) (j:Int) (by omega)
  have ret := power_lift f _ per q 0
  have origin : Rule30FirstWrap.front x (j:Int) 0=false := by
    simp [Rule30FirstWrap.front,seed]; omega
  rw [eq]
  exact (show f (q*2^(2*K-1))=f 0 by simpa only [Nat.zero_add] using ret).trans origin

private theorem power_grows (r : Nat) : r<2^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [Nat.pow_succ]; have := Nat.two_pow_pos r; omega

/-- One index in each block of 2^(2*2^r-1-r) indices is a genuine
first-wrap disagreement at half-size a + index * 2^r * (2u+1).
The same selected index works in every congruent block. -/
theorem every_odd_multiple (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (r a u : Nat) (age : 2^r≤a) :
    ∃ j : Nat, j < 2^(2*2^r-1-r) ∧ ∀c : Nat,
      ¬Agrees x (a+(j+c*2^(2*2^r-1-r))*(2^r*(2*u+1))) := by
  let K := 2^r
  let e := 2*K-1
  let b := 2^(e-r)
  let odd := 2*u+1
  have kpos : 0<K := Nat.two_pow_pos _
  have er : r≤e := by have := power_grows r; dsimp [e,K]; omega
  have factor : b*K=2^e := by
    dsimp only [b,K]
    rw [←Nat.pow_add, Nat.sub_add_cancel er]
  let t := K-a%K
  have rem := Nat.mod_lt a kpos
  have tp : 0<t := by dsimp [t]; omega
  have tk : t≤K := Nat.sub_le _ _
  have aq := Nat.mod_add_div a K
  rw [Nat.mul_comm K (a/K)] at aq
  have start : a+t=(a/K+1)*K := by rw [Nat.succ_mul]; dsimp [t]; omega
  obtain ⟨j,q,jlt,jq⟩ := odd_lift (a/K+1) u (e-r)
  change a/K+1+j*odd=q*b at jq
  refine ⟨j,jlt,?_⟩
  intro c
  let h := a+(j+c*b)*(K*odd)
  have past : t≤h := Nat.le_trans tk (Nat.le_trans age (Nat.le_add_right _ _))
  have mult : h+t=(q+c*odd)*2^e := by
    calc
      h+t = (a+t)+(j*odd)*K+(c*odd)*(b*K) := by
        dsimp only [h]
        rw [Nat.add_mul]
        ac_rfl
      _ = ((a/K+1+j*odd)*K)+(c*odd)*(b*K) := by
        rw [start,Nat.add_mul (a/K+1) (j*odd) K]
      _ = (q+c*odd)*2^e := by
        rw [jq,Nat.mul_assoc q b K,factor,Nat.add_mul]
  exact reject_residue x ux seed h t K (q+c*odd) tp tk past mult

def extra (r : Nat) : Nat := 2*2^r-1-r

def addedBits : Nat→Nat→Nat
  | 0, _ => 0
  | n+1, r => extra r + addedBits n (r + extra r)

def sample (u r a j : Nat) : Nat := a + j*(2^r*(2*u+1))

private theorem sample_refine (u r e a j n : Nat) :
    sample u r a (j+n*2^e)=sample u (r+e) (sample u r a j) n := by
  simp only [sample,Nat.add_mul,Nat.pow_add]; ac_rfl

private theorem index_refine (j z n e l : Nat) :
    j+z*2^e+n*2^(e+l)=j+(z+n*2^l)*2^e := by
  rw [Nat.pow_add,Nat.add_mul]; ac_rfl

private theorem mixed_bound {j z p q : Nat} (hj:j<p) (hz:z<q) :
    j+z*p < p*q := by
  calc
    j+z*p < (z+1)*p := by rw [Nat.succ_mul]; omega
    _ ≤ q*p := Nat.mul_le_mul_right p hz
    _ = p*q := Nat.mul_comm _ _

private theorem power_le (r e : Nat) : 2^r ≤ 2^(r+e) := by
  rw [Nat.pow_add]
  calc
    2^r=2^r*1 := (Nat.mul_one _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.two_pow_pos e)

/-- Inside every arithmetic progression of a fixed dyadic valuation, a
common further residue class excludes all prescribed translates. The index
bound depends only on the valuation and the number of shifts. -/
theorem simultaneous (x : Nat→Int→Bool) (ux : RuleLaw x)
    (seed : ∀z:Int,x 0 z=decide (z=0)) (offsets : List Nat) (r a u : Nat)
    (age : 2^(r+addedBits offsets.length r)≤a) :
    ∃ j : Nat, j<2^(addedBits offsets.length r) ∧ ∀n s : Nat, s∈offsets →
      ¬Agrees x (sample u r a (j+n*2^(addedBits offsets.length r))+s) := by
  induction offsets generalizing r a with
  | nil =>
    refine ⟨0,Nat.two_pow_pos _,?_⟩
    intro n s h
    simp at h
  | cons s tail ih =>
    let e := extra r
    let l := addedBits tail.length (r+e)
    change 2^(r+(e+l))≤a at age
    change ∃ j : Nat, j<2^(e+l) ∧ ∀n t : Nat, t∈s::tail →
      ¬Agrees x (sample u r a (j+n*2^(e+l))+t)
    have large : 2^r≤a+s :=
      Nat.le_trans (power_le r (e+l)) (Nat.le_trans age (Nat.le_add_right _ _))
    obtain ⟨j,hj,block⟩ := every_odd_multiple x ux seed r (a+s) u large
    change j<2^e at hj
    let a' := sample u r a j
    have nextAge : 2^((r+e)+l)≤a' := by
      rw [Nat.add_assoc]
      exact Nat.le_trans age (Nat.le_add_right _ _)
    obtain ⟨z,hz,protect⟩ := ih (r+e) a' nextAge
    change z<2^l at hz
    refine ⟨j+z*2^e,?_,?_⟩
    · rw [Nat.pow_add]
      exact mixed_bound hj hz
    · intro n t ht
      rw [index_refine]
      rcases List.mem_cons.mp ht with same | later
      · subst t
        have h := block (z+n*2^l)
        change ¬Agrees x ((a+s)+(j+(z+n*2^l)*2^e)*(2^r*(2*u+1))) at h
        simpa only [sample,Nat.add_right_comm a s] using h
      · rw [sample_refine]
        exact protect n t later

end Rule30ProgressionGaps

#print axioms Rule30ProgressionGaps.odd_lift
#print axioms Rule30ProgressionGaps.reject_residue
#print axioms Rule30ProgressionGaps.every_odd_multiple
#print axioms Rule30ProgressionGaps.simultaneous
