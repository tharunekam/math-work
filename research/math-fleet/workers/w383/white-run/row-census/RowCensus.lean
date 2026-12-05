import WhitePopulation
import ClockGeometry

/-! A quantitative population lower bound for every sufficiently late row of
the single seed, using disjoint settled-prefix patches or distinct clock jumps.
The qualitative infinitude of eventually black diagonals is established, e.g.,
in the Wolfram sponsor archive (Lemma B2, infinitely_many_black). -/
namespace Rule30RowCensus
open Rule30WhitePopulation Rule30PairSeparation Rule30AdaptiveRun Rule30LeftClocks

private theorem monotone_tally (f : Nat→Bool) (i j : Nat) (h : i≤j) :
    tally f i≤tally f j := by
  induction j with
  | zero => have e : i=0 := by omega; subst i; omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; omega
    · have v:=ih (by omega)
      rw [tally]
      split <;> omega

private theorem two_mono (i j : Nat) (ij : i≤j) : (2:Nat)^i≤2^j := by
  induction j with
  | zero => have e : i=0 := by omega; subst i; omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; omega
    · have pre:=ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem disjoint_blocks (f : Nat→Bool) (s w : Nat)
    (hits : ∀k<s, ∃j, k*w≤j ∧ j<(k+1)*w ∧ f j=true) : s≤tally f (s*w) := by
  induction s with
  | zero => omega
  | succ s ih =>
    have past:=ih (fun k hk=>hits k (by omega))
    obtain ⟨j,lo,hi,on⟩:=hits s (by omega)
    have l:=monotone_tally f (s*w) j lo
    have r:=monotone_tally f (j+1) ((s+1)*w) (by omega)
    rw [tally,on] at r
    change tally f j+1≤tally f ((s+1)*w) at r
    omega

/-- A site's eventual period either stays fixed or doubles at the next site. -/
private theorem grows (v : Nat→Nat→Bool) (i : Nat) : clock v (i+1)≤2*clock v i := by
  by_cases e : EventuallyPeriodic (v (i+1)) (clock v i)
  · rw [clock_keep e]; omega
  · exact (clock_jump e).le

/-- Counts every true site from physical position -a to physical position a. -/
def rowWeight (x : Nat→Int→Bool) (a : Nat) := tally (fun j => site x (j+2) a) (2*a+1)

/-- The stated explicit threshold is O(s*4^s). Each large enough row
therefore contains at least s black sites, including for s=0. -/
theorem row_weight_lower (x : Nat→Int→Bool) (seed : Rule30WhiteGap.single x)
    (law : RuleLaw x) (a s : Nat)
    (age : (s*(2*(2^s+1))+4)*(4*2^s)≤a) : s≤rowWeight x a := by
  let v:=site x
  let f:=fun j : Nat=>v (j+2) a
  let P:=2^s
  let w:=2*(P+1)
  let H:=s*w+2
  have Ppos : 0<P := by have h:=two_mono 0 s (by omega); change 1≤P at h; omega
  have wpos : 0<w := by dsimp [w]; omega
  have old : (H+2)*(4*P)≤a := age
  have room : H≤a := by
    have l:=Nat.mul_le_mul_left (H+2) (show 1≤4*P by omega)
    rw [Nat.mul_one] at l
    omega
  have base:=site_base x seed law
  have chain:=site_chain x law
  change s≤tally f (2*a+1)
  by_contra no
  have short (i : Nat) (inside : i≤H) : tally f i<s := by
    have e:=monotone_tally f i (2*a+1) (by omega)
    omega
  have power (i : Nat) (inside : i≤H) : clock v i≤2^(tally f i) := by
    induction i with
    | zero => change 1≤(2:Nat)^0; decide
    | succ i ih =>
      have prev:=ih (by omega)
      by_cases same : EventuallyPeriodic (v (i+1)) (clock v i)
      · rw [clock_keep same]
        exact Nat.le_trans prev (two_mono _ _ (monotone_tally f i (i+1) (by omega)))
      · have pc : clock v i≤P :=
          Nat.le_trans prev (two_mono _ _ (by have e:=short i (by omega); omega))
        have up1:=grows v i
        have up2:=grows v (i+1)
        have hi : clock v (i+2)≤4*P := by omega
        have tt : (i+2)*clock v (i+2)≤a :=
          Nat.le_trans (Nat.mul_le_mul (by omega : i+2≤H+2) hi) old
        have pref:=prefix_bound v base chain (i+2)
        obtain ⟨T,_,on⟩:=jump_marks base chain i same
        have here : f i=true := constant_from_cycle (clock_pos v (i+2))
          (pref (i+2) (by omega)) on a tt
        rw [clock_jump same,tally,here]
        change 2*clock v i≤2^(tally f i+1)
        rw [Nat.pow_succ]
        omega
  let p:=clock v H
  have ppos : 0<p := clock_pos _ _
  have small : p≤P := Nat.le_trans (power H (by omega))
    (two_mono _ _ (by have e:=short H (by omega); omega))
  have HP : H*p≤a :=
    Nat.le_trans (Nat.mul_le_mul (show H≤H+2 by omega) (show p≤4*P by omega)) old
  have pref:=prefix_bound v base chain H
  have hits (k : Nat) (ks : k<s) : ∃j, k*w≤j ∧ j<(k+1)*w ∧ f j=true := by
    have top : (k+1)*w≤s*w := Nat.mul_le_mul_right w (by omega)
    have block : (k+1)*w=k*w+w := Nat.succ_mul k w
    let lo:=k*w
    let hi:=(k+1)*w-1
    have forbid:=no_periodic_patch x (fun _ _=>false) seed law (fun _ _=>rfl)
      a lo hi p 1 ppos (by decide)
      (by dsimp [lo,hi,w] at *; omega)
      (fun j hj q=>pair_clock x H (H*p) p a j pref HP (by dsimp [hi,H] at *; omega) q)
      (fun _ _=>rfl)
    by_contra missing
    apply forbid
    intro z zlo zhi
    let j:=(z+(a:Int)).toNat
    have jlo : k*w≤j := by dsimp [j,lo] at *; omega
    have jhi : j<(k+1)*w := by dsimp [j,hi] at *; omega
    have eq : ((j+2:Nat):Int)-2-(a:Int)=z := by dsimp [j]; omega
    cases bit : f j with
    | false =>
      change x a (((j+2:Nat):Int)-2-(a:Int))=false at bit
      rwa [eq] at bit
    | true => exact False.elim (missing ⟨j,jlo,jhi,bit⟩)
  have many:=disjoint_blocks f s w hits
  have few:=short (s*w) (by dsimp [H]; omega)
  omega

end Rule30RowCensus
#print axioms Rule30RowCensus.disjoint_blocks
#print axioms Rule30RowCensus.row_weight_lower
