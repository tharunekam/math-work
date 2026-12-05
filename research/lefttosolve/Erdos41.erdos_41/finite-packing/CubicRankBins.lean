module

prelude
public import FiniteRankWeightTest

@[expose] public section
namespace Erdos41.CubicRankBins
open IntegerHistogram PrimitiveQuarticMass FiniteWindowDuality WindowOverlapCapacity
open WindowEnergyExpansion QuadrupleEnumeration FiniteRankWeightTest

theorem flatten {α β : Type} (bins : List α) (members : α → List β) (F : β → Int) :
    total F (bins.flatMap members)=total (fun j => total F (members j)) bins := by
  have append (xs ys : List β) : total F (xs++ys)=total F xs+total F ys := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih => simp only [List.cons_append,total,ih]; omega
  induction bins with
  | nil => rfl
  | cons j js ih => simp only [List.flatMap_cons,append,ih,total]

theorem compress (bins : List Nat) (members : Nat → List Nat) (label : Nat → Nat)
    (labels : ∀j∈bins,∀i∈members j,label i=j) (F : Nat → Int) :
    total (fun i => F (label i)) (bins.flatMap members) =
    total (fun j => ((members j).length:Int)*F j) bins := by
  rw [flatten]
  apply total_congr
  intro j hj
  rw [←const_total]
  apply total_congr
  intro i hi
  rw [labels j hj i hi]

/-- Exact compression of the ordered rank-pair sum to the square bin table. -/
theorem compress_pairs (bins : List Nat) (members : Nat → List Nat) (label : Nat → Nat)
    (labels : ∀j∈bins,∀i∈members j,label i=j) (F : Nat → Nat → Int) :
    total (fun p : Nat × Nat => F (label p.1) (label p.2))
      (pairs (bins.flatMap members) (bins.flatMap members)) =
    total (fun p : Nat × Nat => ((members p.1).length:Int)*((members p.2).length:Int)*F p.1 p.2)
      (pairs bins bins) := by
  let ranks := bins.flatMap members
  rw [total_pairs,total_pairs]
  have outer := compress bins members label labels (fun j => total (fun i => F j (label i)) ranks)
  rw [outer]
  apply total_congr
  intro j _
  rw [compress bins members label labels (F j),←total_left]
  apply total_congr
  intro k _
  simp only [Int.mul_assoc]

/-- A finite B₃ row satisfying rank-bin caps must pass this numeric weighted
test on the bin table. The conclusion contains no unknown physical sites. -/
theorem necessary (bins : List Nat) (members : Nat → List Nat) (label : Nat → Nat)
    (labels : ∀j∈bins,∀i∈members j,label i=j)
    (rankDistinct : (bins.flatMap members).Nodup) (image : Nat → Nat)
    (inj : ∀i∈bins.flatMap members,∀j∈bins.flatMap members,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => x∈(bins.flatMap members).map image))
    (vertex : Nat → Int) (M : Int) (positive : 0≤M)
    (maximum : ∀j∈bins,(vertex j)^4≤M)
    (cap : Nat → Nat) (bounded : ∀i∈bins.flatMap members,image i≤cap (label i))
    (H top : Nat) (top_ok : ∀j∈bins,∀k∈bins,cap j+cap k≤top)
    (g : Int → Int) (test : Nat → Nat → Int)
    (nonneg : ∀j∈bins,∀k∈bins,0≤test j k)
    (lower : ∀j∈bins,∀k∈bins,∀t : Int, 1-(H:Int)≤t → t≤(cap j:Int)+cap k → test j k≤g t) :
    ((H:Int)*total (fun p : Nat × Nat => ((members p.1).length:Int)*((members p.2).length:Int)*
      (((vertex p.1)^2+(vertex p.2)^2)*test p.1 p.2)) (pairs bins bins))^2 ≤
      (((H*H:Nat):Int)*(8*total (fun j => ((members j).length:Int)*(vertex j)^4) bins) +
        (((4*(bins.flatMap members).length^3:Nat):Int)*(4*M))*(H:Int)) *
      total (fun t => (g t)^2) (centers H top) := by
  let ranks := bins.flatMap members
  have has {i : Nat} (hi : i∈ranks) : label i∈bins := by
    obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp hi
    simpa only [labels j hj i member] using hj
  have derived := ranked ranks rankDistinct image (inverseOf ranks image)
    (inverse_left ranks image inj) unique (fun i => vertex (label i)) M positive
    (fun i hi => maximum _ (has hi)) H (centers H top) (centers_distinct H top) g
    (fun p => test (label p.1) (label p.2)) (fun i hi j hj => nonneg _ (has hi) _ (has hj))
    (by
      intro i hi j hj u hu
      have a := bounded i hi
      have b := bounded j hj
      have c := top_ok _ (has hi) _ (has hj)
      exact complete H top _ (by omega) (by omega) u hu)
    (by
      intro i hi j hj t ht band_hit
      have htLimits := (center_mem H top t).mp ht
      have bandpos : t≤(image i:Int)+image j ∧
          (image i:Int)+image j < t+H := of_decide_eq_true band_hit
      have a := bounded i hi
      have b := bounded j hj
      exact lower _ (has hi) _ (has hj) t htLimits.1 (by omega))
  have weights := compress bins members label labels (fun j => (vertex j)^4)
  have sums := compress_pairs bins members label labels
    (fun j k => ((vertex j)^2+(vertex k)^2)*test j k)
  change ((H:Int)*total (fun p : Nat × Nat =>
    ((vertex (label p.1))^2+(vertex (label p.2))^2)*test (label p.1) (label p.2))
      (pairs (bins.flatMap members) (bins.flatMap members)))^2 ≤ _ at derived
  rw [sums,weights] at derived
  exact derived

end Erdos41.CubicRankBins
#print axioms Erdos41.CubicRankBins.compress
#print axioms Erdos41.CubicRankBins.compress_pairs
#print axioms Erdos41.CubicRankBins.necessary
