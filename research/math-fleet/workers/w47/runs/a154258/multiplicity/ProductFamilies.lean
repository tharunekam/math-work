module

prelude
public import Init.Data.List.Nat.Range
public import Init.Data.List.Pairwise
public import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

noncomputable def productFamily {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun a => ys.map (fun b => (a,b))

theorem length_productFamily {α β : Type} (xs : List α) (ys : List β) :
    (productFamily xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [productFamily]
  | cons x xs ih =>
    change ((ys.map fun b => (x,b)) ++ productFamily xs ys).length =
      (xs.length+1)*ys.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul]
    omega

theorem mem_productFamily {α β : Type} {xs : List α} {ys : List β} {t : α × β} :
    t ∈ productFamily xs ys ↔ t.1 ∈ xs ∧ t.2 ∈ ys := by
  rcases t with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨x,hx,hmap⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hmap
    change (x,y) = (a,b) at he
    cases he
    exact ⟨hx,hy⟩
  · rintro ⟨ha,hb⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem nodup_map_of_injective_on {α β : Type} (f : α → β) {xs : List α}
    (h : xs.Nodup) (hinj : ∀ a∈xs, ∀ b∈xs, f a=f b → a=b) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact h.imp_of_mem fun ha hb hne he => hne (hinj _ ha _ hb he)

theorem nodup_productFamily {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (productFamily xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact nodup_map_of_injective_on (fun b => (a,b)) hy
      (fun _ _ _ _ eq => congrArg Prod.snd eq)
  · apply hx.imp
    intro a b hab u hu v hv eq
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hu
    obtain ⟨j,_,hj⟩ := List.mem_map.mp hv
    change (a,i)=u at hi
    change (b,j)=v at hj
    exact hab (congrArg Prod.fst (hi.trans (eq.trans hj.symm)))

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.length_productFamily
#print axioms A154258.Multiplicity.Core.mem_productFamily
#print axioms A154258.Multiplicity.Core.nodup_productFamily
