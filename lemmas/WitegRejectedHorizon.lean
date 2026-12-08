module
public import WitegRejectedExpansion
public import Init.Data.List.Nat.Range
@[expose] public section
namespace WitegRejectedHorizon
open WitegForest

def slabList (c : Config) (L : Nat) (tags js : List Nat) : List Pair :=
  js.flatMap fun j => candidates c (L*2^j) tags

def charges (tags : List Nat) (xs : List Pair) : List Pair :=
  xs.filterMap fun (p,d) => if 1 < d then some (p,leastTag d tags) else none

def updateFloor (q a : Nat) (v : Pair) := if q == v.2 then min a v.1 else a

def floorFrom (q base : Nat) (xs : List Pair) : Nat := xs.foldl (updateFloor q) base

theorem floorFrom_le_base (q base : Nat) (xs : List Pair) : floorFrom q base xs ≤ base := by
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    apply Nat.le_trans (ih (updateFloor q base hd))
    unfold updateFloor
    split
    · exact Nat.min_le_left .. 
    · exact Nat.le_refl _

theorem floorFrom_mono (q : Nat) (xs : List Pair) {a b : Nat} (h : a ≤ b) :
    floorFrom q a xs ≤ floorFrom q b xs := by
  induction xs generalizing a b with
  | nil => exact h
  | cons hd tl ih =>
    apply ih (a := updateFloor q a hd) (b := updateFloor q b hd)
    unfold updateFloor
    split
    · exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) h, Nat.min_le_right ..⟩
    · exact h

theorem floorFrom_ge (q : Nat) (xs : List Pair) {stop base : Nat}
    (baseOK : stop ≤ base) (large : ∀ p ∈ xs, stop ≤ p.1) : stop ≤ floorFrom q base xs := by
  induction xs generalizing base with
  | nil => exact baseOK
  | cons hd tl ih =>
    apply ih (base := updateFloor q base hd) _ (fun t ht => large t (List.mem_cons_of_mem _ ht))
    unfold updateFloor
    split
    · exact Nat.le_min.mpr ⟨baseOK,large hd (by simp)⟩
    · exact baseOK

theorem cutoff_le_full (q D stop : Nat) (before later : List Pair)
    (far : ∀ p ∈ later, stop ≤ p.1) :
    floorFrom q (min stop D) before ≤ floorFrom q D (before ++ later) := by
  let f := floorFrom q (min stop D) before
  have fs : f ≤ stop := Nat.le_trans (floorFrom_le_base ..) (Nat.min_le_left _ _)
  have fb : f ≤ floorFrom q D before := floorFrom_mono q before (Nat.min_le_right _ _)
  change f ≤ (before ++ later).foldl (updateFloor q) D
  rw [List.foldl_append]
  exact floorFrom_ge q later fb (fun p hp => Nat.le_trans fs (far p hp))

theorem candidate_lower {c : Config} {L : Nat} {tags : List Nat} {p : Pair}
    (h : p ∈ candidates c L tags) : L ≤ p.1 := by
  obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp hd
  dsimp only at hi
  split at hi
  next cond =>
    obtain rfl := Option.some.inj hi
    exact cond.2.1
  next => contradiction

theorem charged_lower {xs : List Pair} (tags : List Nat) {stop : Nat}
    (allLarge : ∀ p ∈ xs, stop ≤ p.1) : ∀ p ∈ charges tags xs, stop ≤ p.1 := by
  intro p hp
  obtain ⟨⟨n,d⟩,h,eq⟩ := List.mem_filterMap.mp hp
  dsimp only at eq
  split at eq
  next =>
    obtain rfl := Option.some.inj eq
    exact allLarge (n,d) h
  next => contradiction

def defaultFloor (c : Config) (L q : Nat) : Nat := min (64*L) (2*q*min L c.Z - 1)

def shortFloor (c : Config) (L : Nat) (tags : List Nat) (q k : Nat) : Nat :=
  floorFrom q (min (L*2^k) (defaultFloor c L q))
    (charges tags (slabList c L tags ((List.range 6).take k)))

def fullFloor (c : Config) (L : Nat) (tags : List Nat) (q : Nat) : Nat :=
  floorFrom q (defaultFloor c L q) (charges tags (slabList c L tags (List.range 6)))

theorem shortFloor_le_full (c : Config) (L : Nat) (tags : List Nat) (q k : Nat) :
    shortFloor c L tags q k ≤ fullFloor c L tags q := by
  let f := fun j => candidates c (L*2^j) tags
  let lo := charges tags (((List.range 6).take k).flatMap f)
  let hi := charges tags (((List.range 6).drop k).flatMap f)
  have hc : lo ++ hi = charges tags (slabList c L tags (List.range 6)) := by
    unfold lo hi charges slabList
    rw [← List.filterMap_append, ← List.flatMap_append, List.take_append_drop]
  unfold fullFloor
  rw [← hc]
  apply cutoff_le_full (before := lo) (later := hi)
  apply charged_lower
  intro p hp
  obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hp
  rw [List.range_eq_range', List.drop_range'] at hj
  have ge : k ≤ j := by simpa using (List.mem_range'_1.mp hj).1
  exact Nat.le_trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) ge)) (candidate_lower hm)

theorem capacity_full (c : Config) (L : Nat) (tags : List Nat) :
    capacity c L tags = Fraction.product
      (tags.map (fun q => ceiling (max L (max (2*q-1) (fullFloor c L tags q))))) := rfl

#print axioms shortFloor_le_full
end WitegRejectedHorizon
