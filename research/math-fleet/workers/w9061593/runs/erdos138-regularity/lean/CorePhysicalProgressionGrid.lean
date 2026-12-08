module
prelude
public import CoreInheritedResiduePartition
public import Init.Classical
public import Init.RCases

public section

namespace E138Regularity.PhysicalProbeSampling

/-- Mutually inverse maps retain the actual origin and natural stride
of every cell in the original interval. -/
structure CorePhysicalGrid (N : Nat) where
  Cell : Type
  start : Cell → Nat
  stride : Cell → Nat
  length : Cell → Nat
  put : ((c : Cell) × Fin (length c)) → Fin N
  get : Fin N → ((c : Cell) × Fin (length c))
  put_get : ∀ z, put (get z)=z
  get_put : ∀ z, get (put z)=z
  value : ∀ c t, (put ⟨c,t⟩).val=start c+t.val*stride c

theorem core_physical_grid_of_residue (N q K : Nat) (qp : 0<q) (kp : 0<K) (room : q*K≤N) :
    ∃ P : CorePhysicalGrid N, ∀ c, P.stride c=q ∧ K≤P.length c ∧ P.length c<2*K := by
  obtain ⟨len,shape,inside,unique,onto⟩ := core_inherited_residue_partition N q K qp kp room
  let count (e : Fin q) := N/q+(if e.val<N%q then 1 else 0)
  let C := (e : Fin q) × Fin (count e/K)
  let size (i : C) := len i.1 i.2
  let Site := (e : Fin q) × ((b : Fin (count e/K)) × Fin (len e b))
  let packed : ((c : C) × Fin (size c)) → Site := fun z => ⟨z.1.1,z.1.2,z.2⟩
  let unpacked : Site → ((c : C) × Fin (size c)) := fun z => ⟨⟨z.1,z.2.1⟩,z.2.2⟩
  let put (z : (c : C) × Fin (size c)) : Fin N :=
    ⟨z.1.1.val+q*(z.1.2.val*K+z.2.val),inside (packed z)⟩
  have covers (x : Fin N) : ∃ z, put z=x := by
    obtain ⟨w,h⟩ := onto x.val x.isLt
    exact ⟨unpacked w,Fin.ext h⟩
  let get (x : Fin N) := Classical.choose (covers x)
  have put_get (x : Fin N) : put (get x)=x := Classical.choose_spec (covers x)
  have inj (z w : (c : C) × Fin (size c)) (h : put z=put w) : z=w :=
    congrArg unpacked (unique (packed z) (packed w) (congrArg Fin.val h))
  let P : CorePhysicalGrid N :=
    { Cell := C, start := fun c => c.1.val+q*(c.2.val*K), stride := fun _ => q, length := size,
      put := put, get := get, put_get := put_get, get_put := fun z => inj _ _ (put_get (put z)),
      value := by
        rintro ⟨e,b⟩ t
        change e.val+q*(b.val*K+t.val)=e.val+q*(b.val*K)+t.val*q
        rw [Nat.mul_add,←Nat.add_assoc,Nat.mul_comm q t.val] }
  exact ⟨P,fun c => ⟨rfl,(shape c.1 c.2).1,(shape c.1 c.2).2⟩⟩

end E138Regularity.PhysicalProbeSampling
