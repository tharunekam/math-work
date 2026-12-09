import EightGraphMeaning
import Mathlib.Data.Finset.Card

namespace Erdos19.EightGraph

variable {P : Type*} [DecidableEq P]

private def ends (k : Nat) : Vertex × Vertex :=
  let p:=(pairs[k]?).getD (0,0)
  (vertex p.1,vertex p.2)

private theorem ends_of_pair : ∀ i j : Vertex,i≠j →
    ends (edge i.val j.val)=(i,j) ∨ ends (edge i.val j.val)=(j,i) := by decide +kernel

def physicalBits (rows : Vertex → Finset P) (k : Nat) : Bool :=
  decide (Disjoint (rows (ends k).1) (rows (ends k).2))

theorem physical_bit (rows : Vertex → Finset P) {i j : Vertex} (diff : i≠j) :
    physicalBits rows (edge i.val j.val)=decide (Disjoint (rows i) (rows j)) := by
  rcases ends_of_pair i j diff with h|h
  · simp [physicalBits,h]
  · simp [physicalBits,h,disjoint_comm]

theorem Order.injective (a : Order) : Function.Injective a.f := by
  intro i j eq
  exact (a.left i).symm.trans ((congrArg a.inv eq).trans (a.left j))

def Order.equiv (a : Order) : Vertex ≃ Vertex where
  toFun := a.f
  invFun := a.inv
  left_inv := a.left
  right_inv := a.right

def FiveColorable (rows : Vertex → Finset P) : Prop :=
  ∃ color : Vertex → Fin 5,∀ i j : Vertex,i≠j →
    (rows i∩rows j).Nonempty → color i≠color j

theorem forced_disjoint {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s) (i j : Vertex)
    (h : needed s i j=some true) : Disjoint (rows (a.f i)) (rows (a.f j)) := by
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have v:=real i j true h
  rw [physical_bit rows (fun eq => ij (a.injective eq))] at v
  exact of_decide_eq_true v

theorem forced_meet {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s) (i j : Vertex)
    (h : needed s i j=some false) : (rows (a.f i)∩rows (a.f j)).Nonempty := by
  have ij : i≠j := by rintro rfl; simp [needed] at h
  have v:=real i j false h
  rw [physical_bit rows (fun eq => ij (a.injective eq))] at v
  by_contra empty
  have dis : Disjoint (rows (a.f i)) (rows (a.f j)) :=
    Finset.disjoint_left.mpr (fun _ irow jrow => empty ⟨_,Finset.mem_inter.mpr ⟨irow,jrow⟩⟩)
  simp [dis] at v

/-- Pull the canonical five colors back by the explicit inverse permutation. -/
theorem five_of_tiers {rows : Vertex → Finset P} {a : Order} {s : Shape}
    (real : Realizes (physicalBits rows) a s)
    (same : ∀ i j : Vertex,i≠j → tier s i=tier s j → needed s i j=some true) :
    FiveColorable rows := by
  refine ⟨fun i => tier s (a.inv i),?_⟩
  intro i j ij meet equality
  have diff : a.inv i≠a.inv j := by
    intro eq
    exact ij ((a.right i).symm.trans ((congrArg a.f eq).trans (a.right j)))
  have dis:=forced_disjoint real (a.inv i) (a.inv j) (same _ _ diff equality)
  rw [a.right,a.right] at dis
  obtain ⟨v,hv⟩:=meet
  exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2

theorem six_of_shape {rows : Vertex → Finset P} {a : Order}
    (real : Realizes (physicalBits rows) a .six) {i j : Vertex}
    (hi : i.val<6) (hj : j.val<6) (diff : i≠j) :
    (rows (a.f i)∩rows (a.f j)).Nonempty :=
  forced_meet real i j (by simp [needed,diff,hi,hj])

theorem five_of_matching {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .matching) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

theorem five_of_triangle {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .triangle) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

theorem five_of_four {rows : Vertex → Finset P} {a : Order}
    (h : Realizes (physicalBits rows) a .four) : FiveColorable rows :=
  five_of_tiers h (by intro i j ne same; simp [needed,ne,same])

#print axioms five_of_tiers
#print axioms six_of_shape
end Erdos19.EightGraph
