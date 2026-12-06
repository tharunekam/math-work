import W51ForcedWordReduction
import W51ForcedPrefixes

/-! At a fixed phase of the period, R2 becomes a question about one
autonomous map on the natural numbers. Its target is a finite set of
residues modulo 2^p, determined by the prescribed temporal word. -/
namespace W51.ForcedPeriodMap
open W51.ForcedPacked W51.ForcedCompanion W51.ForcedWordReduction

def Hit (w : Nat → Bool) (n h : Nat) : Prop :=
  ∃ r, r<h ∧ w r=true ∧ (companion w n r).testBit 0=w (r+1)

private theorem through_companion (w : Nat → Bool) (n h : Nat) :
    (∀ t, t≤h → rows w n t=companion w n t) ↔
      ∀ t, t<h → w t=true → (companion w n t).testBit 0≠w (t+1) := by
  constructor
  · intro same t early on
    have missing := (through w n h).mp same t early on
    change (rows w n t).testBit 0≠w (t+1) at missing
    rwa [same t (by omega)] at missing
  · intro avoids t early
    induction t with
    | zero => rfl
    | succ t ih =>
      change tick (w t) (rows w n t)=noise (w t) (w (t+1)) (companion w n t)
      rw [ih (by omega)]
      exact (same_step _ _ _).mpr (avoids t (by omega))

theorem finite_hits (w : Nat → Bool) (n h : Nat) : Hit w n h ↔
    ∃ r, r<h ∧ w r=true ∧ cells w n r 0=w (r+1) := by
  classical
  constructor
  · rintro ⟨r,early,on,hit⟩
    apply Classical.byContradiction
    intro no
    have eq := (through w n h).mpr (fun t ht hb same => no ⟨t,ht,hb,same⟩)
    exact (through_companion w n h).mp eq r early on hit
  · rintro ⟨r,early,on,hit⟩
    apply Classical.byContradiction
    intro no
    have eq := (through_companion w n h).mpr (fun t ht hb same => no ⟨t,ht,hb,same⟩)
    exact (through w n h).mp eq r early on hit

def Target (p z residue : Nat) : Prop :=
  ∃ r : Fin p, digit p z r.val=true ∧
    (scan (digit p z) p 0 residue).testBit r.val=digit p z (r.val+1)

instance (p z residue : Nat) : Decidable (Target p z residue) := by
  unfold Target
  infer_instance

/-- Only the first p spatial bits are needed to test all marked phases
of one period, even though the full companion orbit is unbounded. -/
theorem target_iff (p z n : Nat) : Target p z (n%2^p) ↔ Hit (digit p z) n p := by
  let w := digit p z
  have initial (j : Nat) (small : j<p) : cells w (n%2^p) 0 j=cells w n 0 j := by
    change (n%2^p).testBit j=n.testBit j
    rw [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and]
  have observed (r : Nat) (early : r<p) : (scan w p 0 (n%2^p)).testBit r=cells w n r 0 :=
    (scan_value w (n%2^p) p r early).trans
      (W51.ForcedPrefixes.prefix_local (physical w _) (physical w _) p initial r 0 (by omega))
  rw [finite_hits]
  constructor
  · rintro ⟨r,on,hit⟩
    exact ⟨r.val,r.isLt,on,(observed r.val r.isLt).symm.trans hit⟩
  · rintro ⟨r,early,on,hit⟩
    exact ⟨⟨r,early⟩,on,(observed r early).trans hit⟩

def cycle (p z n : Nat) := companion (digit p z) n p

def iterate (p z n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => cycle p z (iterate p z n k)

private theorem aligned (p z k r : Nat) : digit p z (k*p+r)=digit p z r := by
  unfold digit
  rw [Nat.mul_add_mod_self_right]

private theorem restart (p z n k r : Nat) :
    companion (digit p z) n (k*p+r)=
      companion (digit p z) (companion (digit p z) n (k*p)) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change noise (digit p z (k*p+r)) (digit p z (k*p+r+1))
      (companion (digit p z) n (k*p+r))=noise (digit p z r) (digit p z (r+1))
      (companion (digit p z) (companion (digit p z) n (k*p)) r)
    rw [aligned p z k r,show k*p+r+1=k*p+(r+1) by omega,aligned,ih]

theorem cycle_iterates (p z n k : Nat) :
    iterate p z n k=companion (digit p z) n (k*p) := by
  induction k with
  | zero => simp only [iterate,Nat.zero_mul,companion]
  | succ k ih =>
    change companion (digit p z) (iterate p z n k) p=_
    rw [ih,Nat.succ_mul,restart]

theorem escape_iff (p z n : Nat) (positive : 0<p) :
    (∃ t, rows (digit p z) n t≠companion (digit p z) n t) ↔
      ∃ k, Target p z ((iterate p z n k)%2^p) := by
  let w := digit p z
  rw [separation_iff]
  constructor
  · rintro ⟨t,on,hit⟩
    obtain ⟨r,_,atBlack,reading⟩ := (finite_hits w n (t+1)).mpr ⟨t,by omega,on,hit⟩
    let k := r/p
    let j := r%p
    have small : j<p := Nat.mod_lt r positive
    have back : k*p+j=r := by
      change (r/p)*p+(r%p)=r
      rw [Nat.mul_comm (r/p) p,Nat.div_add_mod]
    have b0 : w (k*p+j)=w j := aligned p z k j
    have b1 : w (k*p+j+1)=w (j+1) := by
      rw [show k*p+j+1=k*p+(j+1) by omega]; exact aligned p z k (j+1)
    refine ⟨k,(target_iff p z (iterate p z n k)).mpr ⟨j,small,?_,?_⟩⟩
    · rwa [←b0,back]
    · rw [cycle_iterates,←restart]
      change (companion w n (k*p+j)).testBit 0=w (j+1)
      rwa [←b1,back]
  · rintro ⟨k,target⟩
    obtain ⟨j,_,on,hit⟩ := (target_iff p z (iterate p z n k)).mp target
    have b0 : w (k*p+j)=w j := aligned p z k j
    have b1 : w (k*p+j+1)=w (j+1) := by
      rw [show k*p+j+1=k*p+(j+1) by omega]; exact aligned p z k (j+1)
    rw [cycle_iterates,←restart] at hit
    have all : Hit w n (k*p+j+1) :=
      ⟨k*p+j,by omega,b0.trans on,hit.trans b1.symm⟩
    obtain ⟨t,_,black,reading⟩ := (finite_hits w n (k*p+j+1)).mp all
    exact ⟨t,black,reading⟩

/-- One autonomous integer map and one finite target per encoded
driver suffice for the entire conjunction of R2 hypotheses. -/
theorem both_iff_escape : H1 ∧ W51.IsolatedDriver.H2 ↔
    ∀ p z n : Nat, 0<p → 0<z → z<2^p → ∃ k, Target p z ((iterate p z n k)%2^p) := by
  rw [both_iff_arithmetic]
  exact ⟨fun condition p z n hp hz fit => (escape_iff p z n hp).mp (condition p z n hp hz fit),
    fun escape p z n hp hz fit => (escape_iff p z n hp).mpr (escape p z n hp hz fit)⟩

#print axioms finite_hits
#print axioms target_iff
#print axioms cycle_iterates
#print axioms escape_iff
#print axioms both_iff_escape
end W51.ForcedPeriodMap
