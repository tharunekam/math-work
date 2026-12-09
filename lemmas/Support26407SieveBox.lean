prelude
import Support26407PackingFloor
import Support26407PackingMembership
import Support26407PackingTable
import Support26407PackingRemainder

namespace Support26407SieveBox
open Force8191Euler Support26407DirectMasks Support26407PackingRows
open Support26407PackingPhysical

/-- The search checks every pair in [1,52] × [0,9] in increasing order of its root. -/
def leafBox (t : Nat) : List Nat :=
  ((List.range 52).flatMap fun i =>
    (List.range 10).map fun b => 2^(i+1)*41^b*t-1).mergeSort

theorem mem_leafBox_iff (q t : Nat) : q ∈ leafBox t ↔
    ∃ a b : Nat, 1 ≤ a ∧ a ≤ 52 ∧ b < 10 ∧ q = 2^a*41^b*t-1 := by
  rw [leafBox, List.mem_mergeSort]
  constructor
  · intro h
    obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact ⟨i+1,b,Nat.succ_pos _,List.mem_range.mp hi,List.mem_range.mp hb,rfl⟩
  · rintro ⟨a,b,ha,loa,hb,rfl⟩
    refine List.mem_flatMap.mpr ⟨a-1,List.mem_range.mpr (by omega),?_⟩
    exact List.mem_map.mpr ⟨b,List.mem_range.mpr hb,by rw [Nat.sub_add_cancel ha]⟩

def minPrime (K : List Nat) := max 18128 (eulerNum K / (2*K.prod-eulerNum K))

/-- The Python comparison uses the reduced Euler fraction; reducing by a
common positive divisor leaves its quotient floor unchanged. -/
theorem floor_ratio {rn rd g : Nat} (K : List Nat) (hg : 0 < g)
    (numerator : eulerNum K = rn*g) (denominator : K.prod = rd*g) :
    minPrime K = max 18128 (rn/(2*rd-rn)) := by
  unfold minPrime
  rw [numerator,denominator,← Nat.mul_assoc,← Nat.sub_mul]
  congr 1
  exact Nat.mul_div_mul_right _ _ hg

def forbidden (a : Arm) (V : List Nat) :=
  core a (actual a V) ++ (names a).filter (fun q => !V.contains q)

theorem outside_fields (a : Arm) (V : List Nat) (nd : V.Nodup) (base : anchors a ⊆ V) :
    let K := core a (actual a V)
    let out := remainder V K
    V.Perm (K++out) ∧ ∀ q ∈ out, q ∈ V ∧ q ∉ forbidden a V := by
  let K := core a (actual a V)
  let out := remainder V K
  obtain ⟨kn,inc⟩ := actual_fields a V base
  have part := split V K kn inc
  refine ⟨part,?_⟩
  intro q hq
  have hv := part.mem_iff.mpr (List.mem_append_right K hq)
  refine ⟨hv,?_⟩
  intro h
  rcases List.mem_append.mp h with hK|absent
  · exact (List.pairwise_append.mp (part.nodup_iff.mp nd)).2.2 q hK q hq rfl
  · have hn := (List.mem_filter.mp absent).2
    simp at hn
    exact hn hv

/-- A physical outside vertex strictly exceeds both floor terms. -/
theorem outside_large (a : Arm) {V : List Nat} (nd : V.Nodup) (base : anchors a ⊆ V)
    (small : ∀ q ∈ V, q ≤ 18128 → q ∈ anchors a) {u v : Nat} (hu : 0 < u) (hv : 0 < v)
    (positive : ∀ q ∈ V, 0 < q)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    {q : Nat} (hq : q ∈ remainder V (core a (actual a V))) :
    minPrime (core a (actual a V)) < q := by
  obtain ⟨part,fields⟩ := outside_fields a V nd base
  obtain ⟨mem,allowed⟩ := fields q hq
  have above : 18128 < q := by
    apply Nat.lt_of_not_ge
    intro h
    exact allowed (List.mem_append_left _ (List.mem_append_left _ (small q mem h)))
  exact Nat.max_lt.mpr ⟨above,Support26407PackingFloor.outside_gt_floor hu hv V _ _ positive part hq balance⟩

def candidates (t floor : Nat) (forbid : List Nat) (composite : Nat → Bool) : List Nat :=
  (leafBox t).filter (fun q => decide (floor < q ∧ q ∉ forbid) && !composite q)

theorem candidate_of_form {q t a b floor : Nat} (forbid : List Nat) (composite : Nat → Bool)
    (form : q+1=2^a*41^b*t) (ha : 1 ≤ a) (boundA : a ≤ 52) (hb : b < 10)
    (large : floor < q) (allowed : q ∉ forbid) (survives : composite q = false) :
    q ∈ candidates t floor forbid composite := by
  refine List.mem_filter.mpr ⟨(mem_leafBox_iff q t).mpr ⟨a,b,ha,boundA,hb,by omega⟩,?_⟩
  simp [large,allowed,survives]

#print axioms mem_leafBox_iff
#print axioms floor_ratio
#print axioms outside_fields
#print axioms outside_large
#print axioms candidate_of_form
end Support26407SieveBox
