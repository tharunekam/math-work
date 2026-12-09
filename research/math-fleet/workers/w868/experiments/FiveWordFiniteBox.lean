import Mathlib.Topology.Compactness.Compact
import W868Draft.FiveWordCayleyGraph

/-!
# FiveWordFiniteBox

Finite coordinate boxes in the five-word graph and compactness for finite-palette Ramsey witnesses.
-/

namespace W868.FiveWordRamsey

open Set

def InBox (n : ℕ) (x : Vertex) : Prop := x.support ⊆ Finset.range n

abbrev Box (n : ℕ) := {x : Vertex // InBox n x}

instance (n : ℕ) : Finite (Box n) :=
  Finite.of_injective (fun x : Box n => (fun i : Fin n => x.val i)) (by
    intro x y eq
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    by_cases lt : i < n
    · exact congrFun eq ⟨i,lt⟩
    · have zero (z : Box n) : z.val i = 0 := Finsupp.notMem_support_iff.mp
        (fun hi => lt (Finset.mem_range.mp (z.property hi)))
      rw [zero x,zero y])

private abbrev Triple := Vertex × Vertex × Vertex

private def Fits (n : ℕ) (t : Triple) : Prop :=
  InBox n t.1 ∧ InBox n t.2.1 ∧ InBox n t.2.2 ∧
  graph.Adj t.1 t.2.1 ∧ graph.Adj t.2.1 t.2.2 ∧ graph.Adj t.1 t.2.2

private def mono {K : Type} (t : Triple) (p : Sym2 Vertex → K) : Prop :=
  p s(t.1,t.2.1) = p s(t.2.1,t.2.2) ∧ p s(t.2.1,t.2.2) = p s(t.1,t.2.2)

/-- One finite initial box works uniformly for all colourings with the same finite palette. -/
private theorem uniform_box (K : Type) [Finite K] :
    ∃ n : ℕ, ∀ p : Sym2 Vertex → K, ∃ t : Triple, Fits n t ∧ mono t p := by
  classical
  let _ : TopologicalSpace K := ⊥
  let _ : DiscreteTopology K := ⟨rfl⟩
  let U (n : ℕ) : Set (Sym2 Vertex → K) := ⋃ t : {t : Triple // Fits n t}, {p | mono t.val p}
  have openEq (a b : Sym2 Vertex) : IsOpen {p : Sym2 Vertex → K | p a = p b} := by
    change IsOpen ((fun f : Sym2 Vertex → K => (f a,f b)) ⁻¹' {v : K × K | v.1 = v.2})
    exact (isOpen_discrete {v : K × K | v.1 = v.2}).preimage
      ((continuous_apply a).prodMk (continuous_apply b))
  have opened (n : ℕ) : IsOpen (U n) :=
    isOpen_iUnion fun t => (openEq _ _).inter (openEq _ _)
  have covered : univ ⊆ ⋃ n, U n := by
    intro p _
    obtain ⟨x,y,z,xy,yz,xz,a,b⟩ := graph_finite_ramsey p
    obtain ⟨n,block⟩ := Finset.exists_nat_subset_range (x.support ∪ y.support ∪ z.support)
    have bx : InBox n x := fun _ hi => block (Finset.mem_union_left _ (Finset.mem_union_left _ hi))
    have by' : InBox n y := fun _ hi => block (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
    have bz : InBox n z := fun _ hi => block (Finset.mem_union_right _ hi)
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr
      ⟨⟨(x,y,z),bx,by',bz,xy,yz,xz⟩,a,b⟩⟩
  have monotoneU {n m : ℕ} (nm : n ≤ m) : U n ⊆ U m := by
    intro p hp
    obtain ⟨⟨t,bx,by',bz,xy,yz,xz⟩,h⟩ := mem_iUnion.mp hp
    have larger {v : Vertex} (hv : InBox n v) : InBox m v := hv.trans (Finset.range_mono nm)
    exact mem_iUnion.mpr ⟨⟨t,larger bx,larger by',larger bz,xy,yz,xz⟩,h⟩
  obtain ⟨n,all⟩ := isCompact_univ.elim_directed_cover U opened covered
    (fun n m => ⟨max n m,monotoneU (le_max_left n m),monotoneU (le_max_right n m)⟩)
  refine ⟨n,fun p => ?_⟩
  obtain ⟨t,h⟩ := mem_iUnion.mp (all (mem_univ p))
  exact ⟨t.val,t.property,h⟩

/-- In the induced subgraph on a finite ternary box, every colouring by this
palette has a monochromatic triangle, even when defined solely on the box. -/
theorem finite_box_ramsey (K : Type) [Finite K] :
    ∃ n : ℕ, ∀ p : Sym2 (Box n) → K, ∃ x y z : Box n,
      graph.Adj x.val y.val ∧ graph.Adj y.val z.val ∧ graph.Adj x.val z.val ∧
      p s(x,y) = p s(y,z) ∧ p s(y,z) = p s(x,z) := by
  classical
  obtain ⟨n,h⟩ := uniform_box K
  let retract (x : Vertex) : Box n := if hx : InBox n x then ⟨x,hx⟩ else ⟨0,by simp [InBox]⟩
  have val {x : Vertex} (hx : InBox n x) : (retract x).val = x := by simp [retract,hx]
  refine ⟨n,fun p => ?_⟩
  obtain ⟨⟨x,y,z⟩,⟨bx,by',bz,xy,yz,xz⟩,a,b⟩ :=
    h (fun edge => p (Sym2.map retract edge))
  refine ⟨retract x,retract y,retract z,?_,?_,?_,a,b⟩
  · simpa only [val bx,val by'] using xy
  · simpa only [val by',val bz] using yz
  · simpa only [val bx,val bz] using xz

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_box_ramsey
