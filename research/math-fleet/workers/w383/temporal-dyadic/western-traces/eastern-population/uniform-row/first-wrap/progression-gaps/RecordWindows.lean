prelude
import FrontierDebt
import ProgressionGaps

namespace Rule30RecordWindows

open Rule30PairSeparation (RuleLaw)
open Rule30PairedRecords (Agrees)
open Rule30DyadicCoordinates (record)
open Rule30PredecessorGaps (record_gap)
open Rule30ProgressionGaps (odd_lift)
open Rule30LeftSeed (physical physical_rule)
open Rule30PinnedFrontier (actual singleton)

/-- Both constructions select the same least nonreturning singleton front site. -/
theorem same_record (s : Nat) : record (physical 1) (2^s)=actual s := by
  let x := physical 1
  have ux : RuleLaw x := physical_rule 1
  have seed : ∀z:Int,x 0 z=decide (z=0) := singleton
  let j := record x (2^s)
  change j=actual s
  by_cases equal : j=actual s
  · exact equal
  by_cases small : j<actual s
  · have kept := (Rule30UniformRays.spec x singleton (physical_rule 1) s).2.2.2 j small 0
    rw [Nat.zero_add] at kept
    change Rule30FirstWrap.front x (j:Int) (2^s)=Rule30FirstWrap.front x (j:Int) 0 at kept
    have diff := Rule30DyadicCoordinates.record_diff x ux seed (2^s) (Nat.two_pow_pos s)
    change (Rule30FirstWrap.front x (j:Int) (2^s) != Rule30FirstWrap.front x (j:Int) 0)=true at diff
    rw [kept] at diff
    simp at diff
  · have earlier : actual s<j := by omega
    have prior := Rule30DyadicCoordinates.before_record x ux seed (2^s) 0 (actual s:Int) (by change (actual s:Int)<(j:Int); omega)
    have flip := Rule30UniformRays.anti x singleton (physical_rule 1) s 0
    change Rule30FirstWrap.front x (actual s:Int) (0+2^s) = !Rule30FirstWrap.front x (actual s:Int) 0 at flip
    rw [prior] at flip
    cases b:Rule30FirstWrap.front x (actual s:Int) 0 <;> simp [b] at flip

theorem returned_length (s loss L : Nat) (start:9≤s) (limit:s<Rule30FrontierDebt.threshold loss)
    (length:2*L+loss≤2*s+7) : 2*L≤record (physical 1) (2^s) := by
  rw [same_record]
  have bound := Rule30FrontierDebt.all_scales loss s start limit
  omega

/-- Every length-N window contains L consecutive actual disagreements whenever
one period plus L fits and the certified frontier extends to offset 2L. -/
theorem interval (a N s loss L : Nat) (start:9≤s) (limit:s<Rule30FrontierDebt.threshold loss)
    (length:2*L+loss≤2*s+7) (short:2*L≤2^s) (room:2^s+L≤N) :
    ∃b : Nat, a≤b ∧ b+L≤a+N ∧ ∀i : Nat, i<L → ¬Agrees (physical 1) (b+i) := by
  let p := 2^s
  let q := (a+L)/p
  have pos : 0<p := Nat.two_pow_pos s
  have division := Nat.mod_add_div (a+L) p
  change (a+L)%p+p*q=a+L at division
  rw [Nat.mul_comm p q] at division
  have remainder := Nat.mod_lt (a+L) pos
  have next : (q+1)*p=q*p+p := Nat.succ_mul q p
  change 2*L≤p at short
  change p+L≤N at room
  have front := returned_length s loss L start limit length
  refine ⟨(q+1)*p-L,by omega,by omega,?_⟩
  intro i hi
  apply record_gap (physical 1) (physical_rule 1) singleton p (q+1) _ (L-i)
  · omega
  · change 2*(L-i)≤record (physical 1) (2^s)
    omega
  · omega
  · omega

/-- All offsets in a span D fail together on the same recurring class of
indices of the original progression. -/
theorem interval_offsets (r u a D s loss : Nat) (base:2^r+D≤a) (start:9≤s)
    (limit:s<Rule30FrontierDebt.threshold loss) (rate:2*(D+2^r)+loss≤2*s+7)
    (large:r≤s) :
    ∃j : Nat, j<2^(s-r) ∧ ∀c z : Nat, z≤D →
      ¬Agrees (physical 1) (a+(j+c*2^(s-r))*(2^r*(2*u+1))+z) := by
  let K := 2^r
  let Q := 2^(s-r)
  let odd := 2*u+1
  let t := D+(K-(a+D)%K)
  have kp : 0<K := Nat.two_pow_pos _
  have rem := Nat.mod_lt (a+D) kp
  have div := Nat.mod_add_div (a+D) K
  rw [Nat.mul_comm K ((a+D)/K)] at div
  have tlo : D<t := by dsimp [t]; omega
  have thi : t≤D+K := by dsimp [t]; omega
  have at' : a+t=((a+D)/K+1)*K := by rw [Nat.succ_mul]; dsimp [t]; omega
  have fact : Q*K=2^s := by dsimp [Q,K]; rw [←Nat.pow_add,Nat.sub_add_cancel large]
  obtain ⟨j,q,hj,hq⟩ := odd_lift ((a+D)/K+1) u (s-r)
  change ((a+D)/K+1)+j*odd=q*Q at hq
  have front := returned_length s loss (D+2^r) start limit rate
  refine ⟨j,hj,?_⟩
  intro c z hz
  let h := a+(j+c*Q)*(K*odd)
  have eq : h+t=(q+c*odd)*2^s := by
    calc
      h+t=(a+t)+(j*odd)*K+(c*odd)*(Q*K) := by
        dsimp only [h]
        rw [Nat.add_mul]
        ac_rfl
      _ = (((a+D)/K+1+j*odd)*K)+(c*odd)*(Q*K) := by
        rw [at',Nat.add_mul ((a+D)/K+1) (j*odd) K]
      _ = (q+c*odd)*2^s := by rw [hq,Nat.mul_assoc q Q K,fact,Nat.add_mul]
  have aged : D+K≤h := by
    change K+D≤a at base
    dsimp only [h]
    omega
  change 2*(D+K)≤record (physical 1) (2^s) at front
  change ¬Agrees (physical 1) (h+z)
  apply record_gap (physical 1) (physical_rule 1) singleton (2^s) (q+c*odd) _ (t-z)
  · omega
  · omega
  · omega
  · omega

end Rule30RecordWindows

#print axioms Rule30RecordWindows.same_record
#print axioms Rule30RecordWindows.returned_length
#print axioms Rule30RecordWindows.interval
#print axioms Rule30RecordWindows.interval_offsets
