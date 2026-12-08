module
prelude
public import CoreOriginalIntervalPartition
public import CoreResidueIndexBounds
public import CoreResidueCoordinates
public import Init.Classical
public import Init.RCases

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Exact disjoint partition of the original interval along any prescribed
positive stride. Every residue class absorbs its own short tail, without
dropping a point. The bounds on block width are independent of the stride. -/
theorem core_inherited_residue_partition (N q K : Nat) (qp : 0<q) (kp : 0<K) (room : q*K≤N) :
    let count := fun e : Fin q => N/q+(if e.val<N%q then 1 else 0)
    ∃ len : (e : Fin q) → Fin (count e/K) → Nat,
      (∀ e b, K≤len e b ∧ len e b<2*K) ∧
      let Site := (e : Fin q) × ((b : Fin (count e/K)) × Fin (len e b))
      let place := fun z : Site => z.1.val+q*(z.2.1.val*K+z.2.2.val)
      (∀ z, place z<N) ∧ (∀ z w, place z=place w → z=w) ∧
      ∀ t, t<N → ∃ z, place z=t := by
  intro count
  have base : K≤N/q := (Nat.le_div_iff_mul_le qp).mpr (by simpa only [Nat.mul_comm K q] using room)
  have enough (e : Fin q) : K≤count e := Nat.le_trans base (Nat.le_add_right _ _)
  let partition (e : Fin q) := core_original_interval_partition (count e) K kp (enough e)
  let len (e : Fin q) := Classical.choose (partition e)
  have data (e : Fin q) := Classical.choose_spec (partition e)
  refine ⟨len,fun e b => ⟨((data e).1 b).1,((data e).1 b).2.1⟩,?_⟩
  intro Site place
  refine ⟨?_,?_,?_⟩
  · intro z
    have inside : z.2.1.val*K+z.2.2.val<count z.1 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left z.2.2.isLt _) ((data z.1).1 z.2.1).2.2
    exact (core_index_in_chain qp z.1.isLt).mpr inside
  · rintro ⟨e,u⟩ ⟨d,v⟩ eq
    change e.val+q*(u.1.val*K+u.2.val)=d.val+q*(v.1.val*K+v.2.val) at eq
    obtain ⟨re,idx⟩ := core_residue_coordinates qp e.isLt d.isLt eq
    have equal : e=d := Fin.ext re
    subst d
    have uv : u=v := (data e).2.1 u v idx
    cases uv
    rfl
  · intro t ht
    let e : Fin q := ⟨t%q,Nat.mod_lt t qp⟩
    have recover : e.val+q*(t/q)=t := by
      change t%q+q*(t/q)=t
      rw [Nat.add_comm]
      exact Nat.div_add_mod t q
    have inside : t/q<count e := (core_index_in_chain qp e.isLt).mp (recover.symm ▸ ht)
    obtain ⟨v,good⟩ := (data e).2.2 (t/q) inside
    refine ⟨⟨e,v⟩,?_⟩
    change e.val+q*(v.1.val*K+v.2.val)=t
    rw [good,recover]

end E138Regularity.PhysicalProbeSampling
