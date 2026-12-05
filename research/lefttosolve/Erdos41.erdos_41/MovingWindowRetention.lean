module
prelude
public import MovingAnnulusPacking

@[expose] public section
namespace Erdos41.MovingWindowRetention
open MovingAnnulusPacking

def kept (seen : Nat → Nat → Prop) (L k v : Nat) : Prop :=
  seen k v ∧ ∀j,j+L≤k → ¬seen j v

/-- Stripping earlier windows charges a physical vertex at most L times,
independently of the windows' sizes, positions and order of overlap. -/
theorem first_band (seen : Nat → Nat → Prop) (L k v first : Nat)
    (retained : kept seen L k v) (original : seen first v) (before : first≤k) :
    k-first<L := by
  have absent := retained.2 first
  rcases Nat.lt_or_ge (k-first) L with good|bad
  · exact good
  · exact False.elim (absent (by omega) original)

/-- Directed close pairs can be counted against one global list after
stripping the first vertex of each row; the second vertex is unrestricted. -/
theorem pair_capacity (seen : Nat → Nat → Prop) (first : Nat → Nat) (L : Nat)
    (rows : List (Nat × (Nat × Nat))) (truePairs : List (Nat × Nat))
    (distinct : rows.Nodup) (covered : ∀e∈rows,e.2∈truePairs)
    (retained : ∀e∈rows,kept seen L e.1 e.2.1)
    (original : ∀e∈rows,seen (first e.2.1) e.2.1 ∧ first e.2.1≤e.1) :
    rows.length≤truePairs.length*L := by
  let code := fun e : Nat × (Nat × Nat) => (e.2,e.1-first e.2.1)
  have nd : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro e f he hf unequal eq
    apply unequal
    change (e.2,e.1-first e.2.1)=(f.2,f.1-first f.2.1) at eq
    have pair := (Prod.mk.injEq ..).mp eq
    have same : first e.2.1=first f.2.1 := congrArg (fun p : Nat × Nat => first p.1) pair.1
    have be := (original e he).2
    have bf := (original f hf).2
    exact Prod.ext (by omega) pair.1
  have cover : (rows.map code)⊆cross truePairs (List.range L) := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have old := original e he
    exact mem_cross (covered e he) (List.mem_range.mpr
      (first_band seen L e.1 e.2.1 (first e.2.1) (retained e he) old.1 old.2))
  simpa only [List.length_map,length_cross,List.length_range] using nd.length_le_of_subset cover

def prefixMass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixMass f n+f n

/-- The discarded vertices have geometric total mass from all earlier
windows. Their overlaps only decrease the number actually removed. -/
theorem geometric_loss (f : Nat → Nat) (C n : Nat) (bound : ∀k<n,f k≤C*2^k) :
    prefixMass f n+C≤C*2^n := by
  induction n with
  | zero => simp [prefixMass]
  | succ n ih =>
    have prev := ih (fun k hk => bound k (by omega))
    have last := bound n (by omega)
    rw [prefixMass,Nat.pow_succ,←Nat.mul_assoc]
    omega

end Erdos41.MovingWindowRetention
#print axioms Erdos41.MovingWindowRetention.first_band
#print axioms Erdos41.MovingWindowRetention.pair_capacity
#print axioms Erdos41.MovingWindowRetention.geometric_loss
