module
prelude
public import NativeGapGram
public import Init.Omega
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.SharedDonorFibres
open NativeGapGram

/-- At a common (h+1)-sum, if two h-site donor multisets of different
roots meet, they must each contain the opposite root. -/
theorem contact {P : Nat → Prop} {k a b z : Nat} (h : UniqueAt P (k+1))
    (ha : P a) (hb : P b) (ab : a ≠ b) {xs ys : List Nat}
    (sx : Supported P xs) (sy : Supported P ys) (lx : xs.length=k+1) (ly : ys.length=k+1)
    (total : a+xs.sum=b+ys.sum) (zx : z ∈ xs) (zy : z ∈ ys) :
    b ∈ xs ∧ a ∈ ys := by
  have ex := List.perm_cons_erase zx
  have ey := List.perm_cons_erase zy
  have lx' := ex.length_eq
  have ly' := ey.length_eq
  simp only [List.length_cons] at lx' ly'
  have sumX := ex.sum_nat
  have sumY := ey.sum_nat
  simp only [List.sum_cons] at sumX sumY
  have tx : Supported P (xs.erase z) := fun v hv => sx v (ex.mem_iff.mpr (.tail _ hv))
  have ty : Supported P (ys.erase z) := fun v hv => sy v (ey.mem_iff.mpr (.tail _ hv))
  obtain ⟨rest,rx,ry⟩ := faces_of_unique h a b ha hb ab _ _ tx ty
    (by omega) (by omega) (by omega)
  exact ⟨ex.mem_iff.mpr (.tail _ (rx.mem_iff.mpr (.head _))),
    ey.mem_iff.mpr (.tail _ (ry.mem_iff.mpr (.head _)))⟩

/-- For fixed total and a specified donor, the rooted record is unique
when the donor and root pools are disjoint. -/
theorem one_root {I : Type u} {P : Nat → Prop} {k z : Nat} (h : UniqueAt P (k+1))
    (root : I → Nat) (donor : I → List Nat) (pr : ∀ i, P (root i))
    (pd : ∀ i, Supported P (donor i)) (lengths : ∀ i, (donor i).length=k+1)
    (disjoint : ∀ i j, root i ∉ donor j) (pin : ∀ i j, root i=root j → i=j)
    {i j : I} (total : root i+(donor i).sum=root j+(donor j).sum)
    (zi : z ∈ donor i) (zj : z ∈ donor j) : i=j := by
  apply pin
  apply Classical.byContradiction
  intro ne
  exact disjoint j i (contact h (pr _) (pr _) ne (pd _) (pd _) (lengths _) (lengths _)
    total zi zj).1

/-- Each donor can hit at most one distinct root per numerical total.
This list statement works with arbitrarily chosen per-root witnesses. -/
theorem palette_fibres {P : Nat → Prop} {k z : Nat} (h : UniqueAt P (k+1))
    (roots totals : List Nat) (nd : roots.Nodup) (donor : Nat → List Nat)
    (pr : ∀ a ∈ roots, P a) (pd : ∀ a ∈ roots, Supported P (donor a))
    (lengths : ∀ a ∈ roots, (donor a).length=k+1)
    (outside : ∀ a ∈ roots, ∀ b ∈ roots, a ∉ donor b)
    (hit : ∀ a ∈ roots, z ∈ donor a)
    (inPalette : ∀ a ∈ roots, a+(donor a).sum ∈ totals) :
    roots.length ≤ totals.length := by
  let code := fun a => a+(donor a).sum
  have inject : ∀ a ∈ roots, ∀ b ∈ roots, code a=code b → a=b := by
    intro a ha b hb eq
    apply Classical.byContradiction
    intro ne
    exact outside b hb a ha (contact h (pr _ ha) (pr _ hb) ne
      (pd _ ha) (pd _ hb) (lengths _ ha) (lengths _ hb) eq (hit _ ha) (hit _ hb)).1
  have mapped : (roots.map code).Nodup := by
    apply List.pairwise_map.mpr
    exact nd.imp_of_mem (fun ha hb ne eq => ne (inject _ ha _ hb eq))
  have sub : roots.map code ⊆ totals := by
    intro value hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact inPalette _ ha
  simpa only [List.length_map] using mapped.length_le_of_subset sub

end Erdos41.SharedDonorFibres
