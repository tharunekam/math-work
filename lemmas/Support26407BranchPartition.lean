prelude
import Support26407SieveFloor
import Support26407FactorSupportRows
import Support26407ZeroCheck

namespace Support26407BranchPartition
open Force8191Euler Repeated41TailRows Support26407DirectMasks Support26407PackingRows
open Support26407FactorSupport Support26407PackingPhysical Support26407SieveFloor
open Support26407SieveBox (minPrime)

def known (arm : Arm) (m : Nat) (present : List Nat) := core arm m ++ present

def forbid (arm : Arm) (present absent : List Nat) :=
  Support26407ZeroCheck.banned arm ++ present ++ absent

/-- For an actual mask, every named or fixed prime that belongs to the full
support belongs to the original core. -/
theorem core_of_banned {arm : Arm} {m p : Nat} {V : List Nat}
    (row : m = actual arm V) (hp : p ∈ V) (hb : p ∈ Support26407ZeroCheck.banned arm) :
    p ∈ core arm m := by
  rw [row]
  rcases List.mem_append.mp hb with fixed | named
  · exact List.mem_append_left _ fixed
  · apply List.mem_append_right
    rw [show selected arm (actual arm V) = (names arm).filter (fun x => V.contains x)
      from Support26407PhysicalMask.choose_encode _ _]
    exact List.mem_filter.mpr ⟨named,List.contains_iff_mem.mpr hp⟩

/-- Enlarge the actual core by specified present primes and remove its named
primes, all additional present primes, and all assumed absent primes from the
outside search. The quotient of the enlarged core supplies its strict floor. -/
theorem partition (arm : Arm) (m : Nat) (present absent : List Nat)
    {V : List Nat} {u v seed : Nat}
    (nd : V.Nodup) (base : anchors arm ⊆ V) (row : m = actual arm V)
    (added : present ⊆ V) (missing : ∀ t ∈ absent, t ∉ V)
    (nk : (known arm m present).Nodup)
    (dominates : 18128 ≤ eulerFloor (known arm m present))
    (hu : 0<u) (hv : 0<v) (pos : ∀ t ∈ V, 0<t)
    (child : ∀ p ∈ V, ∀ t, PrimeDivisors t → t≠2 → t≠41 → t∣p+1 → t∈V)
    (unique : ∀ t ∈ V, ∀ p ∈ V, ∀ w ∈ V, t∣p+1 → t∣w+1 → p=w)
    (seedExclusive : ∀ t ∈ V, t∣2^seed+1 → ∀ p ∈ V, ¬t∣p+1) (ha : seed%4=2)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod) :
    let K := known arm m present
    Laws V K (remainder V K) ∧
      ∀ q ∈ remainder V K, minPrime K < q ∧ q ∉ forbid arm present absent := by
  let K := known arm m present
  have orig : core arm m ⊆ V := row ▸ (actual_fields arm V base).2
  have inc : K ⊆ V := by
    intro t ht
    exact (List.mem_append.mp ht).elim (fun h => orig h) (fun h => added h)
  have laws := laws_of_seed nd nk inc child unique seedExclusive ha
  refine ⟨laws,?_⟩
  intro q hq
  have high := Support26407PackingFloor.outside_gt_floor hu hv V K _ pos laws.parts hq balance
  refine ⟨Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt dominates high,high⟩,?_⟩
  have full := outside_mem laws hq
  have exterior := out_not_core laws hq
  intro ban
  rcases List.mem_append.mp ban with old | no
  · rcases List.mem_append.mp old with named | extra
    · exact exterior (List.mem_append_left _ (core_of_banned row full named))
    · exact exterior (List.mem_append_right _ extra)
  · exact missing q no full

#print axioms partition
end Support26407BranchPartition
