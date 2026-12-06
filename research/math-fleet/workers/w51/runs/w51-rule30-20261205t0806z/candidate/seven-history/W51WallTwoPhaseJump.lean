import W51WallTwoPhaseValuation

/-! Accelerated test for the even-time zero-wall boundary. Each block
uses the valuation of 3n-1 or 3n+1 to find its first discrepancy.
An even discrepancy is a physical failure. An odd discrepancy advances
to the immediately following even tick and the same test resumes.
Thus an infinite orbit passes the even-time law exactly when every
visited integer passes its arithmetic block test. -/
namespace W51.WallTwoPhaseJump

open W51.ForcedPacked W51.WallTwoPhaseValuation

def halves : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,y => if y%2=0 then halves k (y/2)+1 else 0

private theorem halves_exact (k y : Nat) (pos : 0<y) (room : y≤k) :
    2^(halves k y)∣y ∧ ¬2^(halves k y+1)∣y := by
  induction k generalizing y with
  | zero => omega
  | succ k ih =>
    by_cases even : y%2=0
    · let q := y/2
      have decomp := Nat.mod_add_div y 2
      have twice : y=2*q := by dsimp only [q]; omega
      have starts := ih q (by omega) (by omega)
      have shift (d : Nat) : 2^(d+1)∣y ↔ 2^d∣q := by
        rw [Nat.pow_succ',twice,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      rw [halves,if_pos even]
      exact ⟨(shift _).mpr starts.1,fun h => starts.2 ((shift _).mp h)⟩
    · rw [halves,if_neg even]
      exact ⟨Nat.one_dvd _,fun h => even (Nat.dvd_iff_mod_eq_zero.mp h)⟩

def depth (n : Nat) := halves (marker n) (marker n)
def signal (n t : Nat) := cells (fun _ => false) n t 0
def jump (n : Nat) := rows (fun _ => false) n (depth n+1)
def Live (n : Nat) := 0<n ∧ depth n%2=1
def Safe (n : Nat) := ∀ t, t%2=0 → signal n t=true

def chain (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => chain (jump n) k

theorem depth_exact (n : Nat) (pos : 0<n) :
    2^(depth n)∣marker n ∧ ¬2^(depth n+1)∣marker n := by
  have positive : 0<marker n := by unfold marker; split <;> omega
  exact halves_exact _ _ positive (Nat.le_refl _)

theorem detected (n : Nat) (pos : 0<n) :
    (∃ t, t≤depth n ∧ t%2=0 ∧ signal n t=false) ↔ depth n%2=0 :=
  first_even_test n (depth n) pos (depth_exact n pos).1 (depth_exact n pos).2

private theorem shift (n t : Nat) : signal (jump n) t=signal n (depth n+1+t) := by
  have rows_add (a k : Nat) : rows (fun _ => false) (rows (fun _ => false) n a) k=
      rows (fun _ => false) n (a+k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (tick false) ih
  exact congrArg (fun y : Nat => y.testBit 0) (rows_add (depth n+1) t)

private theorem safe_block (n : Nat) (live : Live n) (t : Nat) (le : t≤depth n) (even : t%2=0) :
    signal n t=true := by
  cases e : signal n t with
  | true => rfl
  | false =>
    have hit := (detected n live.1).mp ⟨t,le,even,e⟩
    have odd := live.2
    omega

theorem step_iff (n : Nat) : Safe n ↔ Live n ∧ Safe (jump n) := by
  constructor
  · intro safe
    have pos : 0<n := by
      by_cases z : n=0
      · subst n
        exact Bool.noConfusion (safe 0 (by decide))
      · omega
    have odd : depth n%2=1 := by
      by_cases zero : depth n%2=0
      · obtain ⟨t,_,even,white⟩ := (detected n pos).mpr zero
        exact Bool.noConfusion (white.symm.trans (safe t even))
      · omega
    refine ⟨⟨pos,odd⟩,?_⟩
    intro t even
    rw [shift]
    exact safe _ (by omega)
  · rintro ⟨live,tail⟩ t even
    by_cases early : t≤depth n
    · exact safe_block n live t early even
    · let i := t-(depth n+1)
      have offset : depth n+1+i=t := by dsimp only [i]; omega
      have odd := live.2
      have hi : i%2=0 := by omega
      have out := tail i hi
      rwa [shift,offset] at out

theorem all_blocks (n : Nat) : Safe n ↔ ∀ k, Live (chain n k) := by
  constructor
  · intro safe k
    induction k generalizing n with
    | zero => exact ((step_iff n).mp safe).1
    | succ k ih => exact ih (jump n) ((step_iff n).mp safe).2
  · intro all t even
    induction t using Nat.strongRecOn generalizing n with
    | ind t ih =>
      have live := all 0
      change Live n at live
      by_cases early : t≤depth n
      · exact safe_block n live t early even
      · let i := t-(depth n+1)
        have offset : depth n+1+i=t := by dsimp only [i]; omega
        have small : i<t := by omega
        have odd := live.2
        have parity : i%2=0 := by omega
        have rest (k : Nat) : Live (chain (jump n) k) := all (k+1)
        have result := ih i small (jump n) rest parity
        rwa [shift,offset] at result

/-- The finite-row mortality conjecture at stride two is equivalent to
eventual failure of this explicitly computable valuation test. -/
theorem mortality_iff :
    (∀ n : Nat, ∃ k, signal n (2*k)=false) ↔
    ∀ n : Nat, ∃ i, ¬Live (chain n i) := by
  classical
  constructor
  · intro mortality n
    apply Classical.byContradiction
    intro none
    have all (i : Nat) : Live (chain n i) :=
      Classical.byContradiction (fun bad => none ⟨i,bad⟩)
    obtain ⟨k,no⟩ := mortality n
    exact Bool.noConfusion (no.symm.trans (((all_blocks n).mpr all) (2*k) (by omega)))
  · intro bad n
    apply Classical.byContradiction
    intro none
    have safe : Safe n := by
      intro t even
      have div := Nat.mod_add_div t 2
      have eq : t=2*(t/2) := by omega
      cases h : signal n t with
      | true => rfl
      | false => exact False.elim (none ⟨t/2,by rwa [←eq]⟩)
    obtain ⟨i,failed⟩ := bad n
    exact failed ((all_blocks n).mp safe i)

#print axioms depth_exact
#print axioms detected
#print axioms step_iff
#print axioms all_blocks
#print axioms mortality_iff
end W51.WallTwoPhaseJump
