import BinaryScaleBarrier
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77BinaryNative

open Erdos77Binary Erdos77BinaryScale
open scoped BigOperators

@[instance_reducible] noncomputable def cubeFintype : (n : ℕ) → Fintype (Cube n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := cubeFintype n
    inferInstanceAs (Fintype (Bool × Cube n))

noncomputable instance (n : ℕ) : Fintype (Cube n) := cubeFintype n
noncomputable instance (n : ℕ) : DecidableEq (Cube n) := Classical.decEq _

abbrev Vertex (n : ℕ) := {u : Cube n // u ≠ origin n}

/-- Native Mathlib red/blue graphs on the nonzero binary vectors. -/
def graph (n : ℕ) (s : Bool) : SimpleGraph (Vertex n) where
  Adj u v := Edge n s u.val v.val
  symm := ⟨fun _ _ h => edge_symm h⟩
  loopless := ⟨fun u => edge_irrefl n s u.val⟩

noncomputable instance (n : ℕ) (s : Bool) : DecidableRel (graph n s).Adj :=
  fun _ _ => Classical.propDecidable _

theorem graph_complement (n : ℕ) : graph n false = (graph n true)ᶜ := by
  ext u v
  change Edge n false u.val v.val ↔ u ≠ v ∧ ¬Edge n true u.val v.val
  constructor
  · intro h
    have ne : u.val ≠ v.val := h.2.2.1
    exact ⟨fun e => ne (congrArg Subtype.val e), (edge_partition u.property v.property ne).mp h⟩
  · rintro ⟨hne,h⟩
    exact (edge_partition u.property v.property (fun e => hne (Subtype.ext e))).mpr h

private theorem total_eq_sum (n : ℕ) (f : Cube n → ℤ) : total n f = ∑ u, f u := by
  induction n with
  | zero =>
    exact (Fintype.sum_unique (fun x : Unit => f x)).symm
  | succ n ih =>
    let g : Bool × Cube n → ℤ := fun z => f z
    let h (b : Bool) := ∑ x : Cube n, g (b,x)
    calc
      total (n+1) f = h false + h true :=
        congrArg₂ (·+·) (ih (fun x => g (false,x))) (ih (fun x => g (true,x)))
      _ = h true + h false := add_comm _ _
      _ = ∑ b : Bool, h b := (Fintype.sum_bool h).symm
      _ = ∑ z : Bool × Cube n, g z := (Fintype.sum_prod_type g).symm

theorem mass_eq_card (n : ℕ) (P : Cube n → Prop) [Fintype {u : Cube n // P u}] :
    mass n P = (Fintype.card {u : Cube n // P u} : ℤ) := by
  classical
  have hmem (x : Cube n) : x ∈ Finset.univ.filter P ↔ P x := by simp
  have hc := Fintype.card_of_subtype (Finset.univ.filter P) hmem
  change total n (fun u => if P u then (1:ℤ) else 0) = _
  rw [total_eq_sum, Finset.sum_boole, hc]

private def liftEquiv (n : ℕ) (P : Cube n → Prop) (hn : ∀ u, P u → u ≠ origin n) :
    {u : Vertex n // P u.val} ≃ {u : Cube n // P u} where
  toFun u := ⟨u.val.val,u.property⟩
  invFun u := ⟨⟨u.val,hn u.val u.property⟩,u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem vertex_card (n : ℕ) : (Fintype.card (Vertex n):ℤ) = (2:ℤ)^n-1 :=
  (mass_eq_card n (fun u => u ≠ origin n)).symm.trans (vertices n)

theorem degree_mass (n : ℕ) (s : Bool) (u : Vertex n) :
    ((graph n s).degree u : ℤ) = mass n (Edge n s u.val) := by
  classical
  rw [← SimpleGraph.card_neighborSet_eq_degree, mass_eq_card]
  exact congrArg (fun z : ℕ => (z:ℤ)) (Fintype.card_congr
    (liftEquiv n (Edge n s u.val) (fun _ h => h.2.1)))

theorem codegree_mass (n : ℕ) (s : Bool) (u v : Vertex n) :
    (Fintype.card ((graph n s).commonNeighbors u v) : ℤ) =
      mass n (fun x => Edge n s u.val x ∧ Edge n s v.val x) := by
  classical
  rw [mass_eq_card]
  exact congrArg (fun z : ℕ => (z:ℤ)) (Fintype.card_congr
    (liftEquiv n (fun x => Edge n s u.val x ∧ Edge n s v.val x) (fun _ h => h.1.2.1)))

/-- Actual native Mathlib graph degrees and same-color common-neighbor cards
satisfy the conjectural predecessor caps in the comparison array. -/
theorem native_diagonal_caps (k : ℕ) (hk : 5 ≤ k) :
    let n := exponent k
    (Fintype.card (Vertex n):ℤ) = (cap k k:ℤ)-1 ∧
      (∀ s (u : Vertex n), ((graph n s).degree u : ℤ) ≤ (cap (k-1) k:ℤ)-1) ∧
      (∀ s (u v : Vertex n), u ≠ v →
        (Fintype.card ((graph n s).commonNeighbors u v):ℤ) ≤ (cap (k-2) k:ℤ)-1) := by
  obtain ⟨hc,hd,hm⟩ := local_graph_at_each_scale k hk
  refine ⟨(mass_eq_card _ (fun u => u ≠ origin _)).symm.trans hc, ?_, ?_⟩
  · intro s u
    rw [degree_mass]
    exact hd u.val u.property s
  · intro s u v h
    rw [codegree_mass]
    exact hm u.val v.val u.property v.property (fun e => h (Subtype.ext e)) s s

end Erdos77BinaryNative

#print axioms Erdos77BinaryNative.graph_complement
#print axioms Erdos77BinaryNative.mass_eq_card
#print axioms Erdos77BinaryNative.vertex_card
#print axioms Erdos77BinaryNative.degree_mass
#print axioms Erdos77BinaryNative.codegree_mass
#print axioms Erdos77BinaryNative.native_diagonal_caps
