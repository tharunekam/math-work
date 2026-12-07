import UpperCircleExcess
import RobustPencilEdges

namespace PinnedPencils.ArcIncidence
open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.RobustPencilIncidence (edges edge_cover_of_centre_cost)

/-- Restricting the first-site sum preserves the original ranks even when a
chosen value disappears inside the retained subset. -/
theorem two_local (A X W : Finset Point) (xa : X⊆A) (wa : W⊆A) (K : ℕ) (pos : 0<K)
    {d e : ℝ} (ne : d≠e) (hd : d∈top K (lengthSpectrum A)) (he : e∈top K (lengthSpectrum A)) :
    (∑x∈X,(W.filter (fun w=>dist x w∈({d,e}:Finset ℝ))).card) ≤
      X.card+(8*K-4)*W.card := by
  classical
  let P : Finset ℝ := {d,e}
  have sub : P⊆top K (lengthSpectrum A) := by
    intro r hr
    rcases mem_insert.mp hr with eq|eq
    · simpa [eq] using hd
    · simpa [mem_singleton.mp eq] using he
  let n (x : Point) := (W.filter (fun w=>dist x w∈P)).card
  have h := upper_palette_excess A W wa P K sub
  have sz : P.card=2 := card_pair ne
  have coeff : 2*(2*(2*(K-1)+1))=8*K-4 := by omega
  rw [sz,coeff] at h
  have loc : (∑x∈X,(n x-1))≤∑x∈A,(n x-1) := Finset.sum_le_sum_of_subset_of_nonneg xa (by intros; omega)
  calc
    _≤∑x∈X,(1+(n x-1)) := sum_le_sum (fun x _=>by change n x≤_; omega)
    _=X.card+∑x∈X,(n x-1) := by rw [sum_add_distrib]; simp
    _≤_ := Nat.add_le_add_left (loc.trans h) _

private theorem induced_rows (B : Finset Point) {d e : ℝ} (ne : d≠e) :
    (edges B d).card+(edges B e).card≤
      ∑x∈B,(B.filter (fun w=>dist x w∈({d,e}:Finset ℝ))).card := by
  classical
  let row (x : Point) := ({x}:Finset Point) ×ˢ B.filter (fun w=>dist x w∈({d,e}:Finset ℝ))
  have cap : edges B d∪edges B e ⊆ B.biUnion row := by
    intro p hp
    have both : p∈B.offDiag ∧ dist p.1 p.2∈({d,e}:Finset ℝ) := by
      rcases mem_union.mp hp with a|b
      · exact ⟨(mem_filter.mp a).1,mem_insert.mpr (Or.inl (mem_filter.mp a).2)⟩
      · exact ⟨(mem_filter.mp b).1,mem_insert.mpr
          (Or.inr (mem_singleton.mpr (mem_filter.mp b).2))⟩
    obtain ⟨x,y,_⟩ := mem_offDiag.mp both.1
    exact mem_biUnion.mpr ⟨p.1,x,mem_product.mpr
      ⟨mem_singleton_self _,mem_filter.mpr ⟨y,both.2⟩⟩⟩
  have dis : Disjoint (edges B d) (edges B e) := by
    apply disjoint_left.mpr
    intro p a b
    exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have inner : (B.biUnion row).card≤∑x∈B,(row x).card := card_biUnion_le
  have h := (card_le_card cap).trans inner
  rw [card_union_of_disjoint dis] at h
  simpa [row] using h

/-- Both globally frequent rows are counted jointly on their common support.
The exceptional vertices lose one first-incidence per point of A. -/
theorem common_support (A B W : Finset Point) (ba : B⊆A) (wa : W⊆A) (K : ℕ) (pos : 0<K)
    {d e : ℝ} (ne : d≠e) (hd : d∈top K (lengthSpectrum A)) (he : e∈top K (lengthSpectrum A))
    (dp : A.card<pairMultiplicity A d) (ep : A.card<pairMultiplicity A e)
    (support : ∀x∈A,∀y∈A,x≠y→x∉W→y∉W→(dist x y=d ∨ dist x y=e)→x∈B ∧ y∈B) :
    2*(A.card+2)≤2*((8*K-4)*W.card)+(8*K-3)*B.card := by
  classical
  let C := 8*K-4
  have dlarge : A.card<(edges A d).card/2 := dp
  have elarge : A.card<(edges A e).card/2 := ep
  have cover := edge_cover_of_centre_cost A B W ne (A.card+C*W.card)
    (two_local A A W (fun _ x=>x) wa K pos ne hd he) support
  have inner := (induced_rows B ne).trans (two_local A B B ba ba K pos ne hd he)
  have eq : 8*K-3=C+1 := by dsimp [C]; omega
  rw [eq,Nat.add_mul,Nat.one_mul]
  change (edges B d).card+(edges B e).card≤B.card+C*B.card at inner
  change 2*(A.card+2)≤2*(C*W.card)+(C*B.card+B.card)
  omega

end PinnedPencils.ArcIncidence
#print axioms PinnedPencils.ArcIncidence.two_local
#print axioms PinnedPencils.ArcIncidence.common_support
