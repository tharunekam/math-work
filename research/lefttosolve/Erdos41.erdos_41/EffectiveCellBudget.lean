module
prelude
public import CubicWindowPacking
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.Omega
public import Init.RCases

@[expose] public section
namespace Erdos41.EffectiveCellBudget
open CubicWindowPacking

private theorem minimum_mem (xs : List Nat) (nonempty : xs≠[]) :
    ∃m∈xs, ∀k∈xs, m≤k := by
  induction xs with
  | nil => exact False.elim (nonempty rfl)
  | cons a xs ih =>
    rcases Classical.em (xs=[]) with h|h
    · subst xs
      exact ⟨a,by simp,by simp⟩
    · obtain ⟨m,hm,le⟩ := ih h
      rcases Nat.le_total a m with am|ma
      · refine ⟨a,.head _,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with e|e
        · omega
        · exact Nat.le_trans am (le k e)
      · refine ⟨m,.tail _ hm,?_⟩
        intro k hk
        rcases List.mem_cons.mp hk with e|e
        · omega
        · exact le k e

/-- In a block of B+1 consecutive shell indices, at most L occupied indices
lack an occupied predecessor at every distance from L through L+B. -/
theorem missing_predecessor_block (G : Nat → Prop) (start L B : Nat)
    (xs : List Nat) (nd : xs.Nodup)
    (inside : ∀k∈xs,G k ∧ start≤k ∧ k≤start+B)
    (missing : ∀k∈xs,∀j,G j → j+L≤k → k≤j+L+B → False) :
    xs.length≤L := by
  rcases Classical.em (xs=[]) with e|e
  · subst xs; simp
  · obtain ⟨m,hm,lo⟩ := minimum_mem xs e
    let code := fun k : Nat => k-m
    have distinct : (xs.map code).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ nd
      intro a b ha hb neq equal
      have la := lo a ha
      have lb := lo b hb
      change a-m=b-m at equal
      exact neq (by omega)
    have covered : (xs.map code) ⊆ List.range L := by
      intro n hn
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn
      apply List.mem_range.mpr
      have ms := inside m hm
      have ks := inside k hk
      have lm := lo k hk
      have sep := missing k hk m ms.1
      have within : k≤m+L+B := by omega
      have close : ¬(m+L≤k) := fun far => sep far within
      change k-m<L
      omega
    simpa only [List.length_map,List.length_range] using distinct.length_le_of_subset covered

private theorem same_shell {k l y : Nat} (a : 8^k≤y) (b : y<8^(k+1))
    (c : 8^l≤y) (d : y<8^(l+1)) : k=l := by
  rcases Nat.lt_trichotomy k l with kl|eq|lk
  · have mono := Nat.pow_le_pow_right (n:=8) (by decide) (show k+1≤l from kl)
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans mono c)) b)
  · exact eq
  · have mono := Nat.pow_le_pow_right (n:=8) (by decide) (show l+1≤k from lk)
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans mono a)) d)

/-- All shell rows at one absolute resolution share a single signed integer
budget. The sign bound and the old-vertex cutoff force the outer pair to
be strictly increasing, as required by exact B₃ reconstruction. -/
theorem absolute_charge (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (H : Nat) (ks : List Nat) (rows : Nat → List Row)
    (shells : ks.Nodup) (distinct : ∀k∈ks,(rows k).Nodup)
    (support : ∀k∈ks,∀r∈rows k, P r.x ∧ P r.y ∧ P r.z ∧ H<r.x ∧ r.x<r.y)
    (location : ∀k∈ks,∀r∈rows k, 8^k≤r.y ∧ r.y<8^(k+1))
    (near : ∀k∈ks,∀r∈rows k, -(H : Int)≤r.signedValue ∧ r.signedValue≤H) :
    (ks.flatMap rows).length≤2*H+1 := by
  have nd : (ks.flatMap rows).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨distinct,?_⟩
    apply List.Pairwise.imp_of_mem _ shells
    intro k l hk hl ne r hr s hs eq
    subst s
    have ⟨a,b⟩ := location k hk r hr
    have ⟨c,d⟩ := location l hl r hs
    exact ne (same_shell a b c d)
  apply shared_capacity P uniq _ H nd
  · intro r hr
    obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp hr
    obtain ⟨px,py,pz,old,before⟩ := support k hk r hit
    have upper := (near k hk r hit).2
    change (r.x : Int)+r.y-r.z ≤ H at upper
    exact ⟨px,py,pz,before,by omega⟩
  · intro r hr
    obtain ⟨k,hk,hit⟩ := List.mem_flatMap.mp hr
    exact near k hk r hit

end Erdos41.EffectiveCellBudget
#print axioms Erdos41.EffectiveCellBudget.missing_predecessor_block
#print axioms Erdos41.EffectiveCellBudget.absolute_charge
