module
prelude
public import Init
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.GrowingCliqueUnion

def Stage (E : Nat → Nat → Prop) (b lo hi n : Nat) (xs : List Nat) : Prop :=
  xs.length=n ∧ (∀x∈xs,b+lo<x ∧ x≤b+hi) ∧
  xs.Pairwise (fun x y => x<y ∧ E x y) ∧
  ∀u,b≤u → u≤b+lo → ∀v∈xs,E u v

private theorem ordered_edge {E : Nat → Nat → Prop} {xs : List Nat}
    (pairs : xs.Pairwise (fun x y => x<y ∧ E x y))
    {x y : Nat} (hx : x∈xs) (hy : y∈xs) (xy : x<y) : E x y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    have p := List.pairwise_cons.mp pairs
    rcases List.mem_cons.mp hx with h|h
    · rcases List.mem_cons.mp hy with g|g
      · omega
      · subst x
        exact (p.1 y g).2
    · rcases List.mem_cons.mp hy with g|g
      · have start := (p.1 x h).1
        omega
      · exact ih p.2 h g

/-- One set contains every independently chosen stage, including all its
within-stage and cross-stage edges. The final lower count is in fresh shells. -/
theorem assemble (E : Nat → Nat → Prop) (b : Nat) (R n : Nat → Nat)
    (up : ∀i j,i≤j → R i≤R j)
    (available : ∀j,∃xs,Stage E b (R j) (R (j+1)) (n j) xs) :
    ∃S : Nat → Prop,S b ∧
      (∀x y,S x → S y → x<y → E x y) ∧
      (∀j,∃xs : List Nat,xs.length=n j ∧ xs.Nodup ∧
        ∀x∈xs,S x ∧ b+R j<x ∧ x≤b+R (j+1)) ∧
      ∀j x y,b≤x → x≤b+R j → S y → b+R j<y → E x y := by
  let xs := fun j => Classical.choose (available j)
  have spec (j : Nat) : Stage E b (R j) (R (j+1)) (n j) (xs j) :=
    Classical.choose_spec (available j)
  let S := fun x => x=b ∨ ∃j,x∈xs j
  have future (j x y : Nat) (bx : b≤x) (xj : x≤b+R j) (sy : S y)
      (jy : b+R j<y) : E x y := by
    rcases sy with eq|⟨k,mem⟩
    · omega
    · have supp := (spec k).2.1 y mem
      have jk : j≤k := by
        by_cases h : k+1≤j
        · have stop := up (k+1) j h
          omega
        · omega
      have top := up j k jk
      exact (spec k).2.2.2 x bx (by omega) y mem
  refine ⟨S,Or.inl rfl,?_,?_,future⟩
  · intro x y sx sy xy
    rcases sy with eq|⟨k,mem⟩
    · rcases sx with rfl|⟨j,hx⟩
      · omega
      · have lo := ((spec j).2.1 x hx).1
        omega
    · rcases sx with eq|⟨j,hx⟩
      · subst x
        exact (spec k).2.2.2 b (Nat.le_refl _) (Nat.le_add_right _ _) y mem
      · have lx := (spec j).2.1 x hx
        have ly := (spec k).2.1 y mem
        by_cases same : j=k
        · subst j
          exact ordered_edge (spec k).2.2.1 hx mem xy
        · by_cases earlier : j+1≤k
          · have bound := up (j+1) k earlier
            exact (spec k).2.2.2 x (by omega) (by omega) y mem
          · have bound := up (k+1) j (by omega)
            omega
  · intro j
    refine ⟨xs j,(spec j).1,?_,?_⟩
    · exact (spec j).2.2.1.imp (fun h => Nat.ne_of_lt h.1)
    · intro x hx
      exact ⟨Or.inr ⟨j,hx⟩,(spec j).2.1 x hx⟩

end Erdos41.GrowingCliqueUnion
#print axioms Erdos41.GrowingCliqueUnion.assemble
