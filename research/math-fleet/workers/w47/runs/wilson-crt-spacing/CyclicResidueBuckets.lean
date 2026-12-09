import CyclicResidueRank
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.ModEq

namespace WilsonCRT

/-- Capacity lost when imposing the common sign at every fixed modulus. -/
def residueCost (B : Finset ℕ) : ℕ := ∏ p ∈ B, (p-1)

private def residueCoordinate (n x : ℕ) : Fin (n+1) :=
  ⟨x%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Find a close pair in original chain order. Both natural differences are
bounded, and every prescribed prime sees the same orientation of a 0/1 step.
The moduli for this combinatorial statement need only be at least two. -/
theorem close_forward_moduli (B : Finset ℕ) (hB : ∀ p∈B, 2≤p)
    (k H : ℕ) (x : ℕ → ℕ) (inside : ∀ j≤k, x j≤H) (enough : residueCost B≤k) :
    ∃ i j : ℕ, i<j ∧ j≤k ∧
      (∀ p∈B, x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) ∧
      (k/residueCost B)*(x j-x i)≤H ∧ (k/residueCost B)*(x i-x j)≤H := by
  classical
  let C := residueCost B
  let q := k/C
  let L := H/q+1
  have Cpos : 0<C := by
    apply Finset.prod_pos
    intro p hp
    have two := hB p hp
    omega
  have qpos : 0<q := Nat.div_pos enough Cpos
  have Lpos : 0<L := Nat.succ_pos _
  have cover : H<q*L := Nat.lt_mul_div_succ H qpos
  let bin := fun j : ℕ => x j/L
  have maps : ∀ j ∈ Finset.range (k+1), bin j ∈ Finset.range q := by
    intro j hj
    have hle := inside j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul Lpos).2 (hle.trans_lt cover))
  have cap : (Finset.range q).card*C<(Finset.range (k+1)).card := by
    simp only [Finset.card_range]
    exact Nat.lt_succ_of_le (Nat.div_mul_le_self k C)
  obtain ⟨b,_,large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps cap
  let cell := (Finset.range (k+1)).filter (fun j => bin j=b)
  have many : C<cell.card := large
  let idx := cell.orderEmbOfFin rfl
  have belongs (a : Fin cell.card) : idx a∈cell := cell.orderEmbOfFin_mem rfl a
  let width := fun p : B => p.val-1
  have widths : (∏ p : B, width p)=C := Finset.prod_coe_sort B (fun p : ℕ => p-1)
  have pos (p : B) : 0<width p := by
    have two := hB p p.property
    dsimp [width]
    omega
  let v (a : Fin cell.card) (p : B) := residueCoordinate (width p) (x (idx a))
  have dimension : (∏ p : B, width p)<cell.card := by rw [widths]; exact many
  obtain ⟨a,z,haz,coordinates⟩ := forward_cyclic_residues width pos v dimension
  have ha := Finset.mem_filter.mp (belongs a)
  have hz := Finset.mem_filter.mp (belongs z)
  have same : x (idx a)/L=x (idx z)/L := ha.2.trans hz.2.symm
  have gap {t u : ℕ} (align : t/L=u/L) : q*(u-t)≤H := by
    have ht := Nat.mod_add_div t L
    have hu := Nat.mod_add_div u L
    rw [align] at ht
    have rem := Nat.mod_lt u Lpos
    have small : u-t<L := by omega
    exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ small)).trans (Nat.mul_div_le H q)
  refine ⟨idx a,idx z,idx.strictMono haz,Nat.le_of_lt_succ (Finset.mem_range.mp hz.1),
    ?_,gap same,gap same.symm⟩
  intro p hp
  let p' : B := ⟨p,hp⟩
  have m : width p'+1=p := by
    have two := hB p hp
    change p-1+1=p
    omega
  rcases coordinates p' with eq | eq
  · left
    have h := congrArg Fin.val eq
    change x (idx z)%(width p'+1)=x (idx a)%(width p'+1) at h
    simpa only [m, Nat.ModEq] using h
  · right
    have h := congrArg Fin.val eq
    change x (idx z)%(width p'+1) =
      (x (idx a)%(width p'+1)+1%(width p'+1))%(width p'+1) at h
    rw [← Nat.add_mod, m] at h
    exact h

#print axioms close_forward_moduli
end WilsonCRT
