module
prelude
public import EndpointDiameter
public import ThirteenCellCliques
public import SmoothStretchCrossing

@[expose] public section
namespace Erdos41.FourfoldRankSpread
open CrossingHorizon SmoothStretchCrossing

theorem spread (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x)) : ThirteenCellCliques.Spread a := by
  intro b d pos
  let f := segment a b
  let s := (List.range (d+1)).map f
  have inc : Increasing f := segment_increasing a rising b
  have inj : ∀{i j},f i=f j → i=j := by
    intro i j eq
    by_cases h : i<j
    · exact False.elim ((Nat.ne_of_lt (inc i j h)) eq)
    · by_cases g : j<i
      · exact False.elim ((Nat.ne_of_lt (inc j i g)) eq.symm)
      · omega
  have nd : s.Nodup := by
    apply List.pairwise_map.mpr
    have rn : (List.range (d+1)).Nodup := List.nodup_range
    exact rn.imp (fun ne eq => ne (inj eq))
  have len : s.length=d+1 := by simp [s]
  have support : ∀x∈s,(∃i,f i=x) ∧ x≤f d := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have id := List.mem_range.mp hi
    exact ⟨⟨i,rfl⟩,mono inc (by omega)⟩
  obtain ⟨_,_,_,bound⟩ := EndpointDiameter.finite (fun x => ∃i,f i=x)
    (segment_unique a rising unique b) s (f d) d nd len support
  exact bound pos

theorem every_window (a : Nat → Nat) (rising : Increasing a)
    (unique : ListTripleBridge.Unique (fun x => ∃i,a i=x)) (k b : Nat) :
    ∃xs : List Nat,xs.length=2^k ∧ (∀x∈xs,b≤x ∧ x≤b+13^k) ∧
      xs.Pairwise (fun x y => x<y ∧ (y-x)^3<a y-a x) :=
  ThirteenCellCliques.clique a (fun _ _ h => mono rising h) (spread a rising unique) k b

end Erdos41.FourfoldRankSpread
#print axioms Erdos41.FourfoldRankSpread.spread
#print axioms Erdos41.FourfoldRankSpread.every_window
