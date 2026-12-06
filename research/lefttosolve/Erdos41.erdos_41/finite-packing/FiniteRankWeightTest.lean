module

prelude
public import CubicPairWeightBound

@[expose] public section
namespace Erdos41.FiniteRankWeightTest
open IntegerHistogram WindowEnergyExpansion QuadrupleEnumeration FiniteWindowDuality CubicPairWeightBound

theorem total_congr {α : Type} (xs : List α) (f g : α → Int)
    (same : ∀x∈xs, f x=g x) : total f xs=total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,same x (by simp)]
    rw [ih (fun y hy => same y (List.mem_cons_of_mem _ hy))]

/-- Transport a table on pairs back to the ranks of an injectively indexed
finite list. Only the values of the inverse at the actual sites matter. -/
theorem transport (ranks : List Nat) (image inverse : Nat → Nat)
    (left : ∀i∈ranks,inverse (image i)=i) (F : PairEntry → Int) :
    total (fun p : PairEntry => F (inverse p.1,inverse p.2))
      (pairs (ranks.map image) (ranks.map image)) =
    total F (pairs ranks ranks) := by
  rw [total_pairs,total_pairs,WindowEnergyExpansion.total_map]
  apply total_congr
  intro i hi
  rw [WindowEnergyExpansion.total_map]
  apply total_congr
  intro j hj
  simp only [left i hi,left j hj]

/-- Rank-indexed version of the finite cubic pair test. The weights and the
model lower test are arbitrary functions of ranks; the B₃ condition is
assumed only on the corresponding physical integer sites. -/
theorem ranked (ranks : List Nat) (nd : ranks.Nodup) (image inverse : Nat → Nat)
    (left : ∀i∈ranks,inverse (image i)=i)
    (unique : ListTripleBridge.Unique (fun x => x∈ranks.map image))
    (w : Nat → Int) (M : Int) (posM : 0≤M) (cap : ∀i∈ranks,(w i)^4≤M)
    (H : Nat) (centers : List Int) (ndCenters : centers.Nodup)
    (g : Int → Int) (model : PairEntry → Int)
    (modelPos : ∀ i∈ranks, ∀ j∈ranks,0≤model (i,j))
    (cover : ∀i∈ranks,∀j∈ranks,∀u : Nat,u<H → (image i:Int)+image j-u∈centers)
    (testLower : ∀i∈ranks,∀j∈ranks,∀t∈centers,
      band H ((image i:Int)+image j) t=true → model (i,j)≤g t) :
    ((H:Int)*total (fun p : PairEntry =>
      ((w p.1)^2+(w p.2)^2)*model p) (pairs ranks ranks))^2 ≤
      (((H*H:Nat):Int)*(8*total (fun i => (w i)^4) ranks) +
        (((4*ranks.length^3:Nat):Int)*(4*M))*(H:Int)) *
      total (fun t => (g t)^2) centers := by
  let sites := ranks.map image
  let pull (x : Nat) := w (inverse x)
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
  have bound := CubicPairWeightBound.test sites nr unique pull M posM
    (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      simpa only [pull,left i hi] using cap i hi)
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
  have penergy : total (fun x => (pull x)^4) sites=total (fun i => (w i)^4) ranks := by
    rw [WindowEnergyExpansion.total_map]
    apply total_congr
    intro i hi
    simp only [pull,left i hi]
  have psum : total (fun p => weight pull p*pullModel p) (pairs sites sites) =
      total (fun p : PairEntry => ((w p.1)^2+(w p.2)^2)*model p) (pairs ranks ranks) :=
    transport ranks image inverse left (fun p => ((w p.1)^2+(w p.2)^2)*model p)
  rw [psum,penergy] at bound
  simpa only [sites,List.length_map] using bound

/-- A left inverse for a finite injectively indexed family. -/
noncomputable def inverseOf (ranks : List Nat) (f : Nat → Nat) (x : Nat) : Nat := by
  classical
  exact if h : ∃i∈ranks,f i=x then Classical.choose h else 0

theorem inverse_left (ranks : List Nat) (f : Nat → Nat)
    (inj : ∀i∈ranks,∀j∈ranks,f i=f j → i=j) (i : Nat) (hi : i∈ranks) :
    inverseOf ranks f (f i)=i := by
  classical
  have h : ∃j∈ranks,f j=f i := ⟨i,hi,rfl⟩
  rw [inverseOf,dif_pos h]
  exact inj _ (Classical.choose_spec h).1 i hi (Classical.choose_spec h).2

/-- Integer centers in the inclusive interval [1−H,top]. -/
def centers (H top : Nat) : List Int :=
  (List.range (top+H)).map fun k : Nat => (k:Int)+1-H

theorem centers_distinct (H top : Nat) : (centers H top).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ List.nodup_range
  intro i j _ _ ne eq
  apply ne
  change (i:Int)+1-H=(j:Int)+1-H at eq
  omega

theorem center_mem (H top : Nat) (t : Int) :
    t∈centers H top ↔ 1-(H:Int)≤t ∧ t≤top := by
  constructor
  · intro ht
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
    have h := List.mem_range.mp hk
    constructor <;> omega
  · rintro ⟨lo,hi⟩
    apply List.mem_map.mpr
    refine ⟨(t-1+H).toNat,List.mem_range.mpr (by omega),?_⟩
    omega

/-- At every site in [0,top] these centers include all backward offsets. -/
theorem complete (H top : Nat) (x : Int) (lo : 0≤x) (hi : x≤top)
    (u : Nat) (hu : u<H) : x-u∈centers H top :=
  (center_mem H top _).2 ⟨by omega,by omega⟩

end Erdos41.FiniteRankWeightTest
#print axioms Erdos41.FiniteRankWeightTest.transport
#print axioms Erdos41.FiniteRankWeightTest.ranked
#print axioms Erdos41.FiniteRankWeightTest.inverse_left
#print axioms Erdos41.FiniteRankWeightTest.complete
