prelude
import Support26407FirstCheck
import Support26407FirstMass
import Support26407SieveFloor

namespace Support26407FirstPhysicalCap
open Force8191Euler Repeated41TailRows Support26407DirectMasks Support26407PackingRows
open Support26407PackingPhysical Support26407FactorSupport Support26407ChainGeometry
open Support26407FirstCheck Support26407FirstMass
open Support26407SieveBox (minPrime)
open Support26407ZeroCheck (banned)

/-- Each genuine chain satisfies the cheaper of its unrestricted charge and
its certified first-supplier charge at this root. -/
theorem cap (arm : Arm) (r : Row) (edges : Support26407FirstCheck.edges arm r = true)
    {V out : List Nat} (laws : Laws V (core arm r.mask) out)
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    (outside : ∀ p ∈ out, minPrime (core arm r.mask) < p ∧ p ∉ banned arm)
    {u v : Nat} (hu : 0<u) (hv : 0<v)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) :
    PathBound out (rate r) := by
  intro q tail inside _ steps
  have hq := (ordinary q (outside_mem laws (inside (List.mem_cons_self ..)))).1.1
  have geometric := unrestricted hq inside steps
  have first := Support26407FirstEdge.cap laws ordinary (fun p hp => (outside p hp).1)
    (fun p hp => (outside p hp).2) hu hv balance (g:=1) (by decide)
    (Nat.mul_one _).symm (Nat.mul_one _).symm (lower_ge r q) inside steps
    (fun _ pass => lower_ok edges pass)
  rw [rate,← Nat.mul_min_mul_right]
  exact Nat.le_min_of_le_of_le geometric first

/-- The exact row floor and every named prohibition follow from actual
membership, including the named vertices absent from this row. -/
theorem outside_fields (arm : Arm) (r : Row) {V : List Nat}
    (row : r.mask=actual arm V) (base : anchors arm ⊆ V)
    (laws : Laws V (core arm r.mask) (remainder V (core arm r.mask)))
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {u v : Nat} (hu : 0<u) (hv : 0<v)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) :
    ∀ p ∈ remainder V (core arm r.mask), minPrime (core arm r.mask) < p ∧ p ∉ banned arm := by
  have pos : ∀ p ∈ V, 0<p := fun p hp => Nat.lt_trans Nat.zero_lt_one (ordinary p hp).1.1
  rw [row]
  intro p hp
  refine ⟨Support26407SieveFloor.actual_large arm base hu hv pos laws.child balance hp,?_⟩
  have data := (Support26407SieveBox.outside_fields arm V laws.nodup base).2 p hp
  intro member
  apply data.2
  apply List.mem_append_left
  rcases List.mem_append.mp member with inBase | named
  · exact List.mem_append_left _ inBase
  · apply List.mem_append_right
    rw [show Support26407DirectMasks.selected arm (actual arm V) =
      (names arm).filter (fun t => V.contains t) from Support26407PhysicalMask.choose_encode _ _]
    exact List.mem_filter.mpr ⟨named,List.contains_iff_mem.mpr data.1⟩

/-- The checked row rate bounds the physical outside paths without a
separate floor, exclusion, or per-edge price hypothesis. -/
theorem actual_cap (arm : Arm) (r : Row) (edges : Support26407FirstCheck.edges arm r = true)
    {V : List Nat} (row : r.mask=actual arm V) (base : anchors arm ⊆ V)
    (laws : Laws V (core arm r.mask) (remainder V (core arm r.mask)))
    (ordinary : ∀ p ∈ V, PrimeDivisors p ∧ p≠2 ∧ p≠41)
    {u v : Nat} (hu : 0<u) (hv : 0<v)
    (balance : (u+1)*(v+1)*eulerNum V=2*u*v*V.prod) :
    PathBound (remainder V (core arm r.mask)) (rate r) :=
  cap arm r edges laws ordinary (outside_fields arm r row base laws ordinary hu hv balance) hu hv balance

#print axioms cap
#print axioms outside_fields
#print axioms actual_cap
end Support26407FirstPhysicalCap
