import W868Draft.FiveWordFiniteBox
import W868Draft.ReducedFiniteRetract

/-!
# FiveWordProductRetraction

Finite coordinate box embeddings into reduced products of increasing five-word boxes.
-/

namespace W868.FiveWordRamsey

open Filter W868.ReducedGraphs

def boxGraph (n : ℕ) : SimpleGraph (Box n) := graph.induce {x | InBox n x}

private def zeroBox (n : ℕ) : Box n := ⟨0,by simp [InBox]⟩

private noncomputable def intoBox (n : ℕ) (v : Vertex) : Box n := by
  classical
  exact if h : InBox n v then ⟨v,h⟩ else zeroBox n

private theorem intoBox_val {n : ℕ} {v : Vertex} (h : InBox n v) :
    (intoBox n v).val = v := by simp [intoBox,h]

private theorem intoBox_edge {m n : ℕ} (mn : m ≤ n) {x y : Box m} (h : (boxGraph m).Adj x y) :
    (boxGraph n).Adj (intoBox n x.val) (intoBox n y.val) := by
  change graph.Adj (intoBox n x.val).val (intoBox n y.val).val
  rw [intoBox_val (x.property.trans (Finset.range_mono mn)),
      intoBox_val (y.property.trans (Finset.range_mono mn))]
  exact h

theorem dimensions_eventually_large {I : Type*} (D : Filter I) (dim : I → ℕ) (m : ℕ)
    (smaller : ∀ k < m, ¬ ∃ᶠ i in D, dim i = k) : ∀ᶠ i in D, m ≤ dim i := by
  have avoid : ∀ᶠ i in D, ∀ k : Fin m, dim i ≠ k :=
    eventually_all.mpr (fun k => not_frequently.mp (smaller k k.isLt))
  filter_upwards [avoid] with i hi
  exact Nat.le_of_not_gt (fun lt => hi ⟨dim i,lt⟩ rfl)

/-- The least positive dimension fibre is literally a graph retract of the
ordinary D-reduced product, even if that fibre does not itself belong to D. -/
theorem least_fibre_retraction {I : Type*} (D : Filter I) [D.NeBot] (dim : I → ℕ) (m : ℕ)
    (positive : ∃ᶠ i in D, dim i = m) (smaller : ∀ k < m, ¬ ∃ᶠ i in D, dim i = k) :
    ∃ s : boxGraph m →g reduced D (fun i => boxGraph (dim i)),
    ∃ p : reduced D (fun i => boxGraph (dim i)) →g boxGraph m, Function.LeftInverse p s := by
  classical
  let fibre := {i | dim i = m}
  have proper : (D ⊓ Filter.principal fibre).NeBot := frequently_iff_neBot.mp positive
  obtain ⟨U,le⟩ := Filter.exists_ultrafilter_iff.mpr proper
  have onFibre : ∀ᶠ i in U, dim i = m := le_principal_iff.mp (le.trans inf_le_right)
  apply finite_retract D U (le.trans inf_le_left) (fun i => boxGraph (dim i)) (boxGraph m)
    (fun x i => intoBox (dim i) x.val) (fun _ x => intoBox m x.val)
  · intro x y edge
    exact (dimensions_eventually_large D dim m smaller).mono (fun _ hi => intoBox_edge hi edge)
  · filter_upwards [onFibre] with i eq
    intro x y edge
    exact intoBox_edge (show dim i ≤ m by rw [eq]) edge
  · intro x
    filter_upwards [onFibre] with i eq
    apply Subtype.ext
    have inside : InBox (dim i) x.val := eq.symm ▸ x.property
    rw [intoBox_val inside,intoBox_val x.property]

/-- If the dimensions tend to infinity along D, every finite palette already
fails on a fixed box embedded in the reduced product. -/
theorem unbounded_product_finite_ramsey {I : Type*} (D : Filter I) [D.NeBot] (dim : I → ℕ)
    (unbounded : ∀ k, ¬ ∃ᶠ i in D, dim i = k) (K : Type) [Finite K]
    (paint : Sym2 (D.Product (fun i => Box (dim i))) → K) :
    ∃ x y z, (reduced D (fun i => boxGraph (dim i))).Adj x y ∧
      (reduced D (fun i => boxGraph (dim i))).Adj y z ∧
      (reduced D (fun i => boxGraph (dim i))).Adj x z ∧
      paint s(x,y) = paint s(y,z) ∧ paint s(y,z) = paint s(x,z) := by
  obtain ⟨m,h⟩ := finite_box_ramsey K
  let s (x : Box m) (i : I) := intoBox (dim i) x.val
  let lift (x : Box m) : D.Product (fun i => Box (dim i)) := (s x : D.Product _)
  have edge {x y : Box m} (a : (boxGraph m).Adj x y) :
      (reduced D (fun i => boxGraph (dim i))).Adj (lift x) (lift y) := by
    have large := dimensions_eventually_large D dim m (fun k _ => unbounded k)
    filter_upwards [large,representative_class D (s x),representative_class D (s y)] with i hi hx hy
    simpa only [lift,hx,hy,s] using (intoBox_edge hi a)
  obtain ⟨x,y,z,xy,yz,xz,c,d⟩ := h (fun e => paint (Sym2.map lift e))
  exact ⟨lift x,lift y,lift z,edge xy,edge yz,edge xz,c,d⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.least_fibre_retraction
#print axioms W868.FiveWordRamsey.unbounded_product_finite_ramsey
