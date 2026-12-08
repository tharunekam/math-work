import WitegRejectedShortPrune
namespace WitegRejectedHorizon
open WitegForest

def horizonFrom (c : Config) (L : Nat) (tags : List Nat) (k : Nat) (xs : List Pair) :=
  chargesPrice tags (fun q => max L (max (2*q-1) (floorFrom q
    (min (L*2^k) (defaultFloor c L q)) (charges tags xs))))

theorem horizon_from {c : Config} {L : Nat} {tags : List Nat} {k : Nat} {xs : List Pair}
    (h : slabList c L tags ((List.range 6).take k) = xs) :
    horizonCap c L tags k = horizonFrom c L tags k xs := by
  simp only [horizonCap,shortFloor,h,horizonFrom]

theorem slabs_cons {c : Config} {L : Nat} {tags : List Nat} {j : Nat}
    {js : List Nat} {first rest : List Pair}
    (h : candidates c (L*2^j) tags = first) (hs : slabList c L tags js = rest) :
    slabList c L tags (j::js) = first ++ rest := by simp only [slabList,List.flatMap_cons,h] at hs ⊢; rw [hs]

end WitegRejectedHorizon
