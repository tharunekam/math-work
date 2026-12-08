prelude
import WitegBalancedChild

namespace WitegSlabPartition
open WitegBalance WitegForest WitegChildState

def slab (L : Nat) (pending : List Nat) := pending.filter (fun p => decide (p < 2*L))
def future (L : Nat) (pending : List Nat) := pending.filter (fun p => !decide (p < 2*L))
def pairs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :=
  (slab L pending).map (fun p => (p,cost p))

private theorem ids (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.fst = slab L pending := by
  simp only [pairs,List.map_map,Function.comp_def,List.map_id_fun',id_eq]

private theorem costs (cost : Nat → Nat) (L : Nat) (pending : List Nat) :
    (pairs cost L pending).map Prod.snd = (slab L pending).map cost := by
  simp only [pairs,List.map_map,Function.comp_def]

private theorem split (L : Nat) (pending : List Nat) :
    pending.Perm (slab L pending ++ future L pending) := (List.filter_append_perm _ _).symm

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

/-- Factor the parent ledger along the genuine dyadic partition. Both
numerators and denominators are exact, including an empty slab or future. -/
theorem partition_ledger (cost : Nat → Nat) (L : Nat) {tags pending : List Nat}
    (parent : (pending.map cost).prod ∣ tags.prod * pending.prod) :
    ((pairs cost L pending).map Prod.snd).prod * ((future L pending).map cost).prod ∣
      tags.prod * (((pairs cost L pending).map Prod.fst).prod * (future L pending).prod) := by
  have perm := split L pending
  rw [prod_perm (perm.map cost),List.map_append,List.prod_append,prod_perm perm,List.prod_append] at parent
  simpa only [ids,costs] using parent

/-- At an even lower cutoff, an odd residual divisor of an even successor
is strictly below the cutoff for every donor in its doubled slab. -/
theorem cost_lt {p d v k L : Nat} (evenL : L % 2 = 0) (hi : p < 2*L)
    (hk : 0 < k) (odd : (v*d) % 2 = 1) (form : p+1 = 2^k * (v*d)) :
    0 < d ∧ d < L := by
  have dv : 0 < d := by
    by_cases e : d = 0
    · rw [e,Nat.mul_zero] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have vv : 0 < v := by
    by_cases e : v = 0
    · rw [e,Nat.zero_mul] at odd; omega
    · exact Nat.pos_of_ne_zero e
  have bound := WitegFiniteAbundance.odd_part_lt_slab hk evenL odd form hi
  exact ⟨dv,Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left d vv) bound⟩

/-- Every feasible expansion has a selected child for the actual list of
remaining primes. The child's exact target balance and quotient ledger both
use the complementary filtered list; both its resource pool and pending
order satisfy the inductive hypotheses for the next doubled slab. -/
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {candidates : List (Nat × Nat)}
    {L m d a b : Nat} {r : Fraction} (evenL : L % 2 = 0)
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (parent : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ ∃ k v, 0 < k ∧
      (v*cost p) % 2 = 1 ∧ p+1 = 2^k*(v*cost p))
    (coverage : ∀ p ∈ pending, p < 2*L → (p,cost p) ∈ candidates) :
    let later := future L pending
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm (pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  let actual := pairs cost L pending
  let later := future L pending
  have part : pending.Perm (actual.map Prod.fst ++ later) := by
    simpa only [actual,later,ids] using split L pending
  have actual_mem {p : Nat} (h : p ∈ slab L pending) : p ∈ pending ∧ p < 2*L :=
    ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  have tail_mem (p : Nat) (hp : p ∈ later) : p ∈ pending ∧ 2*L ≤ p := by
    have h := List.mem_filter.mp hp
    exact ⟨h.1,by simpa using h.2⟩
  have original := (List.nodup_append.mp pool).2.1
  have slab_fresh : (slab L pending).Nodup := List.filter_sublist.nodup original
  have dist : actual.Nodup := slab_fresh.map (fun p => (p,cost p))
    (fun _ _ ne he => ne (congrArg Prod.fst he))
  have covered : actual ⊆ candidates := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    obtain ⟨pv,ph⟩ := actual_mem hp
    exact coverage p pv ph
  have small (t : Nat) (ht : t ∈ actual.map Prod.snd) : 0 < t ∧ t < L := by
    rw [show actual.map Prod.snd = (slab L pending).map cost from costs _ _ _] at ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    obtain ⟨pv,ph⟩ := actual_mem hp
    obtain ⟨_,k,v,hk,odd,form⟩ := ground p pv
    exact cost_lt evenL ph hk odd form
  have res (q : Nat) (hq : q ∈ pending) := resources q (List.mem_append_right _ hq)
  obtain ⟨chosen,mem,perm,one,ledger,order,nodup,origin,bal⟩ :=
    WitegBalancedChild.exists_child balance pool part
      (fun q hq => (resources q (List.mem_append_left _ hq)).1)
      (fun q hq => (resources q (List.mem_append_left _ hq)).2)
      dist covered small (fun q hq => (ground q (part.mem_iff.mpr hq)).1)
      (fun q hq => (res q (part.mem_iff.mpr hq)).2) (partition_ledger cost L parent)
  refine ⟨chosen,mem,perm,one,ledger,order,nodup,?_,sorted.filter _,tail_mem,bal⟩
  intro q hq
  rcases List.mem_append.mp hq with tagged | futureMember
  · rcases origin q tagged with fresh | old
    · exact res q (part.mem_iff.mpr (List.mem_append_left _ fresh))
    · exact resources q (List.mem_append_left _ old)
  · exact res q (tail_mem q futureMember).1

#print axioms partition_ledger
#print axioms cost_lt
#print axioms advance
end WitegSlabPartition
