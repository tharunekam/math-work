import ArbitraryFieldRows

namespace Erdos132.ReflectionFiberCount
open Finset
open scoped Classical

/-- For a map whose only repeated value partners are given by one
reflection, charge the exact deficit to the reflected points. -/
theorem count {α β:Type*} (B:Finset α) (f:α→β) (s:α→α)
    (partners:∀x∈B,∀y∈B,x≠y → (f x=f y ↔ s x=y)) :
    2*B.card ≤ 2*(B.image f).card+(B.filter (fun x => s x∈B ∧ s x≠x)).card := by
  classical
  let I := B.image f
  let M := B.filter (fun x => s x∈B ∧ s x≠x)
  have sub : M⊆B := filter_subset _ _
  have mass : B.card=∑d∈I,(B.filter (fun x => f x=d)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f (show x∈B from hx))
  have reflected : M.card=∑d∈I,(M.filter (fun x => f x=d)).card :=
    card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem f (sub hx))
  have local_count (d:β) :
      2*(B.filter (fun x => f x=d)).card≤2+(M.filter (fun x => f x=d)).card := by
    let F := B.filter (fun x => f x=d)
    change 2*F.card≤_
    by_cases small : F.card≤1
    · omega
    · obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1<F.card by omega)
      obtain ⟨xb,dx⟩ := mem_filter.mp hx
      obtain ⟨yb,dy⟩ := mem_filter.mp hy
      have sigma : s x=y := (partners x xb y yb xy).mp (dx.trans dy.symm)
      have cap : F⊆{x,y} := by
        intro z hz
        obtain ⟨zb,dz⟩ := mem_filter.mp hz
        by_cases e : z=x
        · simp [e]
        · have sz := (partners x xb z zb e.symm).mp (dx.trans dz.symm)
          have zy:z=y := sz.symm.trans sigma
          simp [zy]
      have all : F⊆M.filter (fun x => f x=d) := by
        intro z hz
        obtain ⟨zb,dz⟩ := mem_filter.mp hz
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨zb,?_⟩,dz⟩
        by_cases zx : z=x
        · subst z
          rw [sigma]
          exact ⟨yb,xy.symm⟩
        · have sz := (partners z zb x xb zx).mp (dz.trans dx.symm)
          rw [sz]
          exact ⟨xb,zx.symm⟩
      have upper : F.card≤2 := (card_le_card cap).trans card_le_two
      have lower := card_le_card all
      omega
  have total := sum_le_sum (s:=I) (fun d _ => local_count d)
  rw [←mul_sum,sum_add_distrib,←mass,←reflected] at total
  simpa [I,M,Nat.mul_comm] using total

end Erdos132.ReflectionFiberCount
#print axioms Erdos132.ReflectionFiberCount.count
