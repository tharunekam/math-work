module

prelude
public import PairChargeEnergy
public import FiniteRankWeightTest
public import CubicRankBins

@[expose] public section
namespace Erdos41.PairChargeRankTest
open IntegerHistogram FiniteWindowDuality WindowEnergyExpansion QuadrupleEnumeration
open CubicPairWeightBound FiniteRankWeightTest

/-- Transport a physical pair charge and vertex budget through a finite
injective enumeration; only the rank table remains in the bound. -/
theorem ranked (ranks : List Nat) (nd : ranks.Nodup) (image inverse : Nat → Nat)
    (left : ∀i∈ranks,inverse (image i)=i)
    (unique : ListTripleBridge.Unique (fun x => x∈ranks.map image))
    (charge : Nat → Int) (pair : Nat → Nat → Int) (M : Int)
    (nonneg : ∀i,0≤charge i) (posM : 0≤M) (cap : ∀i∈ranks,charge i≤M)
    (pairPos : ∀i j,0≤pair i j)
    (budget : ∀i∈ranks,∀j∈ranks,2*(pair i j)^2≤charge i+charge j)
    (H : Nat) (centers : List Int) (ndCenters : centers.Nodup)
    (g : Int → Int) (model : PairEntry → Int)
    (modelPos : ∀ i∈ranks, ∀ j∈ranks,0≤model (i,j))
    (cover : ∀i∈ranks,∀j∈ranks,∀u : Nat,u<H → (image i:Int)+image j-u∈centers)
    (testLower : ∀i∈ranks,∀j∈ranks,∀t∈centers,
      band H ((image i:Int)+image j) t=true → model (i,j)≤g t) :
    ((H:Int)*total (fun p : PairEntry =>
      pair p.1 p.2*model p) (pairs ranks ranks))^2 ≤
      (((H*H:Nat):Int)*(2*total charge ranks) +
        (((4*ranks.length^3:Nat):Int)*M)*(H:Int)) *
      total (fun t => (g t)^2) centers := by
  let sites := ranks.map image
  let pull (x : Nat) := charge (inverse x)
  let pullPair (x y : Nat) := pair (inverse x) (inverse y)
  let pullModel (p : PairEntry) := model (inverse p.1,inverse p.2)
  have nr : sites.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j hi hj ne eq
    have same := congrArg inverse eq
    rw [left i hi,left j hj] at same
    exact ne same
  have physical {p : PairEntry} (hp : p∈pairs sites sites) :
      ∃i∈ranks, ∃j∈ranks, p=(image i,image j) := by
    obtain ⟨a,b⟩ := (mem_pairs sites sites p).mp hp
    obtain ⟨i,hi,ei⟩ := List.mem_map.mp a
    obtain ⟨j,hj,ej⟩ := List.mem_map.mp b
    exact ⟨i,hi,j,hj,by cases p; simp_all⟩
  have bound := PairChargeEnergy.test sites nr unique pull pullPair M (fun x => nonneg (inverse x)) posM
    (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      simpa only [pull,left i hi] using cap i hi)
    (fun x y => pairPos (inverse x) (inverse y))
    (by
      intro x hx y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      simpa only [pull,pullPair,left i hi,left j hj] using budget i hi j hj)
    H centers ndCenters g pullModel
    (by
      intro p hp
      obtain ⟨i,hi,j,hj,rfl⟩ := physical hp
      simpa only [pullModel,left i hi,left j hj] using modelPos i hi j hj)
    (by
      intro p hp u hu
      obtain ⟨i,hi,j,hj,rfl⟩ := physical hp
      exact cover i hi j hj u hu)
    (by
      intro p hp t ht h
      obtain ⟨i,hi,j,hj,rfl⟩ := physical hp
      simpa only [pullModel,left i hi,left j hj] using testLower i hi j hj t ht h)
  have penergy : total pull sites=total charge ranks := by
    rw [WindowEnergyExpansion.total_map]
    apply total_congr
    intro i hi
    simp only [pull,left i hi]
  have psum : total (fun p => pullPair p.1 p.2*pullModel p) (pairs sites sites) =
      total (fun p : PairEntry => pair p.1 p.2*model p) (pairs ranks ranks) :=
    transport ranks image inverse left (fun p => pair p.1 p.2*model p)
  rw [psum,penergy] at bound
  simpa only [sites,List.length_map] using bound


/-- An actual row obeying the bin caps satisfies this test involving only the bin table. -/
theorem necessary (bins : List Nat) (members : Nat → List Nat) (label : Nat → Nat)
    (labels : ∀j∈bins,∀i∈members j,label i=j)
    (rankDistinct : (bins.flatMap members).Nodup) (image : Nat → Nat)
    (inj : ∀i∈bins.flatMap members,∀j∈bins.flatMap members,image i=image j → i=j)
    (unique : ListTripleBridge.Unique (fun x => x∈(bins.flatMap members).map image))
    (charge : Nat → Int) (pair : Nat → Nat → Int) (M : Int)
    (positive : 0≤M) (nonnegCharge : ∀j,0≤charge j) (maximum : ∀j∈bins,charge j≤M)
    (nonnegPair : ∀j k,0≤pair j k)
    (budget : ∀j∈bins,∀k∈bins,2*(pair j k)^2≤charge j+charge k)
    (cap : Nat → Nat) (bounded : ∀i∈bins.flatMap members,image i≤cap (label i))
    (H top : Nat) (top_ok : ∀j∈bins,∀k∈bins,cap j+cap k≤top)
    (g : Int → Int) (test : Nat → Nat → Int)
    (nonneg : ∀j∈bins,∀k∈bins,0≤test j k)
    (lower : ∀j∈bins,∀k∈bins,∀t : Int, 1-(H:Int)≤t → t≤(cap j:Int)+cap k → test j k≤g t) :
    ((H:Int)*total (fun p : Nat × Nat => ((members p.1).length:Int)*((members p.2).length:Int)*
      (pair p.1 p.2*test p.1 p.2)) (pairs bins bins))^2 ≤
      (((H*H:Nat):Int)*(2*total (fun j => ((members j).length:Int)*charge j) bins) +
        (((4*(bins.flatMap members).length^3:Nat):Int)*M)*(H:Int)) *
      total (fun t => (g t)^2) (centers H top) := by
  let ranks := bins.flatMap members
  have has {i : Nat} (hi : i∈ranks) : label i∈bins := by
    obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp hi
    simpa only [labels j hj i member] using hj
  have derived := PairChargeRankTest.ranked ranks rankDistinct image (inverseOf ranks image)
    (inverse_left ranks image inj) unique (fun i => charge (label i))
    (fun i k => pair (label i) (label k)) M (fun i => nonnegCharge (label i)) positive
    (fun i hi => maximum _ (has hi)) (fun i k => nonnegPair (label i) (label k))
    (fun i hi k hk => budget _ (has hi) _ (has hk)) H (centers H top) (centers_distinct H top) g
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
  have weights := CubicRankBins.compress bins members label labels charge
  have sums := CubicRankBins.compress_pairs bins members label labels
    (fun j k => pair j k*test j k)
  change ((H:Int)*total (fun p : Nat × Nat =>
    pair (label p.1) (label p.2)*test (label p.1) (label p.2))
      (pairs (bins.flatMap members) (bins.flatMap members)))^2 ≤ _ at derived
  rw [sums,weights] at derived
  exact derived

end Erdos41.PairChargeRankTest
#print axioms Erdos41.PairChargeRankTest.ranked
#print axioms Erdos41.PairChargeRankTest.necessary
