prelude
import WitegSlabPartition
import WitegDonorFilter

namespace WitegCoveredSlab
open WitegBalance WitegForest WitegChildState

private theorem mem_dvd {p : Nat} {xs : List Nat} (hp : p ∈ xs) : p ∣ xs.prod := by
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with h|h
    · subst x; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

/-- Before the configured cutoff, a slab donor has z exponent zero. This
uses the actual modulo-three primality exclusion in residue mode, where
slabs can extend beyond z. -/
theorem below_z {p k i j c w z L Z : Nat} (hp : 3 < p) (hk : 0 < k)
    (prime : ∀ t, t ∣ p → t=1 ∨ t=p) (hi : p < 2*L) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (form : p+1 = 2^k * (w^i * (z^j*c))) : j = 0 := by
  cases j with
  | zero => rfl
  | succ j =>
    cases k with
    | zero => omega
    | succ k =>
      have supply : 2*z ∣ p+1 := by
        refine ⟨2^k*(w^i*(z^j*c)),?_⟩
        rw [form,Nat.pow_succ 2,Nat.pow_succ z]
        ac_rfl
      rcases cut with ordinary | ⟨residue,extended⟩
      · have lower := Nat.le_of_dvd (Nat.succ_pos p) supply
        omega
      · have lower := WitegDonorFilter.large_z_donor hp residue prime supply
        omega

/-- The full current ledger forces every genuine slab cost to divide the
tag pool. With the cutoff exclusion this places the exact pair in the
program's actual slabCandidates list. -/
theorem candidates (cost : Nat → Nat) {tags pending : List Nat} {w z L Z : Nat}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    ∀ p ∈ pending, p < 2*L → (p,cost p) ∈
      WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w) := by
  intro p hp hi
  obtain ⟨lo,permitted,k,i,j,hk,odd,form⟩ := ground p hp
  have prime := (resources p (List.mem_append_right _ hp)).2
  have jzero := below_z (by omega : 3 < p) hk prime hi zlo cut form
  have trueOdd : (w^i*cost p)%2=1 := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using odd
  have trueForm : p+1=2^k*(w^i*cost p) := by simpa only [jzero,Nat.pow_zero,Nat.one_mul] using form
  have small := WitegSlabPartition.cost_lt evenL hi hk trueOdd trueForm
  have independent : Nat.Coprime (cost p) pending.prod := by
    have h := WitegFiniteAbundance.costs_coprime_vertices (L := L) (costs := [cost p])
      (vertices := pending) (by simpa using small) (fun q hq => (ground q hq).1)
      (fun q hq => (resources q (List.mem_append_right _ hq)).2)
    simpa using h
  have charge := mem_dvd (List.mem_map.mpr ⟨p,hp,rfl⟩ : cost p ∈ pending.map cost)
  exact WitegFiniteAbundance.slabCandidates_complete evenL hw small.1 hk trueOdd trueForm lo hi
    permitted (fun q hq => (resources q (List.mem_append_left _ hq)).1)
    (fun q hq => (resources q (List.mem_append_left _ hq)).2)
    (independent.dvd_of_dvd_mul_right (Nat.dvd_trans charge ledger))

/-- Both cutoff modes provide an actual visited child from the registered
successor decomposition, current pool, and exact state balance. No choice,
candidate-coverage claim, cost bounds, or pre-factored ledger are assumed. -/
theorem advance (cost : Nat → Nat) {tags pending : List Nat} {w z L Z m d a b : Nat} {r : Fraction}
    (evenL : L%2=0) (largeL : 3 < L) (hw : 2 ≤ w) (zlo : Z ≤ z)
    (cut : L < Z ∨ (z%3=2 ∧ 2*L ≤ 4*Z-1))
    (balance : Balanced r pending m d a b)
    (pool : (tags ++ pending).Nodup) (sorted : pending.Pairwise (· < ·))
    (resources : ∀ q ∈ tags ++ pending, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (pending.map cost).prod ∣ tags.prod*pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted w p = true ∧
      ∃ k i j, 0 < k ∧ (w^i*(z^j*cost p))%2=1 ∧ p+1=2^k*(w^i*(z^j*cost p))) :
    let later := WitegSlabPartition.future L pending
    let cs := WitegFiniteAbundance.slabCandidates L w tags (WitegDonorFilter.permitted w)
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod cs,
      chosen.Perm (WitegSlabPartition.pairs cost L pending) ∧ (kept tags chosen).1 = 1 ∧
      (later.map cost).prod ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen ++ later, 0 < q ∧ ∀ t, t ∣ q → t=1 ∨ t=q) ∧
      later.Pairwise (· < ·) ∧ (∀ p ∈ later, p ∈ pending ∧ 2*L ≤ p) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  apply WitegSlabPartition.advance cost evenL balance pool sorted resources ledger
  · intro p hp
    obtain ⟨lo,_,k,i,j,hk,odd,form⟩ := ground p hp
    exact ⟨lo,k,w^i*z^j,hk,by simpa only [Nat.mul_assoc] using odd,
      by simpa only [Nat.mul_assoc] using form⟩
  · exact candidates cost evenL largeL hw zlo cut resources ledger ground

#print axioms below_z
#print axioms candidates
#print axioms advance
end WitegCoveredSlab
