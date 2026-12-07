module
prelude
public import CubicComparatorPacking

@[expose] public section
namespace Erdos41.CubicComparatorTrimming
open CubicWindowPacking CubicComparatorPacking

private theorem insert_box {α : Type} (a b c : Nat) (make : Nat→Nat→Nat→α)
    (i j k : Nat) (u : i<a) (v : j<b) (w : k<c) :
    make i j k∈ComparatorRankBoxes.box a b c make :=
  List.mem_flatMap.mpr ⟨i,List.mem_range.mpr u,List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr v,List.mem_map.mpr ⟨k,List.mem_range.mpr w,rfl⟩⟩⟩

private def atSlot (site tag x y : Nat) : Row :=
  if tag=0 then ⟨site,x,y⟩ else if tag=1 then ⟨x,site,y⟩ else ⟨x,y,site⟩

private noncomputable def discarded (bad : List Nat) (n : Nat) : List Row :=
  bad.flatMap fun b => ComparatorRankBoxes.box 3 (n+1) (n+1) (atSlot b)

private theorem discarded_length (bad : List Nat) (n : Nat) :
    (discarded bad n).length=bad.length*(3*((n+1)*(n+1))) := by
  induction bad with
  | nil => simp [discarded]
  | cons b bs ih =>
    change (ComparatorRankBoxes.box 3 (n+1) (n+1) (atSlot b)++discarded bs n).length=_
    rw [List.length_append,ComparatorRankBoxes.length,ih]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem discarded_mem (bad : List Nat) (n : Nat) (r : Row)
    (xr : r.x≤n) (yr : r.y≤n) (zr : r.z≤n)
    (hit : r.x∈bad ∨ r.y∈bad ∨ r.z∈bad) : r∈discarded bad n := by
  obtain ⟨x,y,z⟩ := r
  change x∈bad ∨ y∈bad ∨ z∈bad at hit
  change x≤n at xr
  change y≤n at yr
  change z≤n at zr
  rcases hit with h | h | h
  · exact List.mem_flatMap.mpr ⟨x,h,insert_box 3 (n+1) (n+1) (atSlot x) 0 y z (by decide) (by omega) (by omega)⟩
  · exact List.mem_flatMap.mpr ⟨y,h,insert_box 3 (n+1) (n+1) (atSlot y) 1 x z (by decide) (by omega) (by omega)⟩
  · exact List.mem_flatMap.mpr ⟨z,h,insert_box 3 (n+1) (n+1) (atSlot z) 2 x y (by decide) (by omega) (by omega)⟩

/-- Arbitrarily chosen exceptional ranks pay for all model witnesses they
can destroy. Every retained rank is close to the same translated cubic. -/
theorem ledger (f : Nat → Nat) (inc : ∀i j,i<j→f i<f j)
    (unique : ListTripleBridge.Unique (fun a => ∃i,f i=a))
    (scales bad : List Nat) (p q W H n : Nat) (t : Int) (qp : 0<q)
    (cap : 4*(p*W)≤q*H) (nd : scales.Nodup)
    (sep : ∀s∈scales,∀u∈scales,s≠u → 2*s≤u ∨ 2*u≤s)
    (size : ∀s∈scales, 0<s ∧ 150*(s*s)≤W ∧ W≤s^3 ∧ 5*s≤n)
    (near : ∀i,0<i→i≤n→i∉bad→Close f p q t W i) :
    scales.length*W ≤ 150*(2*H+1+bad.length*(3*((n+1)*(n+1)))) := by
  let all := CubicComparatorSamples.rows scales W
  let keep (r : Row) := decide (r.x∉bad ∧ r.y∉bad ∧ r.z∉bad)
  let good := all.filter keep
  have shaped (r : Row) (hr : r∈all) :
      0<r.x ∧ r.x<r.y ∧ r.y<r.z ∧ r.z≤n ∧
        r.x^3+r.y^3≤r.z^3 ∧ r.z^3≤r.x^3+r.y^3+W := by
    obtain ⟨s,hs,layer⟩ := List.mem_flatMap.mp hr
    obtain ⟨sp,_,top,fin⟩ := size s hs
    have sh := CubicComparatorSamples.shape sp top layer
    have low := CubicComparatorSamples.first layer
    omega
  have distinct : all.Nodup := CubicComparatorSamples.all_distinct scales W nd sep
  have goodMem (r : Row) (h : r∈good) : r∈all ∧ r.x∉bad ∧ r.y∉bad ∧ r.z∉bad := by
    obtain ⟨ha,hk⟩ := List.mem_filter.mp h
    exact ⟨ha,of_decide_eq_true hk⟩
  have paid := individual_budget f inc unique good (distinct.filter keep) p q W H t qp cap
    (fun r hr => by have h := shaped r (goodMem r hr).1; omega)
    (fun r hr => by
      have nh := goodMem r hr
      have h := shaped r nh.1
      exact ⟨near _ (by omega) (by omega) nh.2.1,near _ (by omega) (by omega) nh.2.2.1,
        near _ (by omega) (by omega) nh.2.2.2⟩)
  have sub : all ⊆ good++discarded bad n := by
    intro r hr
    have h := shaped r hr
    match decEq (keep r) true with
    | isTrue hk => exact List.mem_append_left _ (List.mem_filter.mpr ⟨hr,hk⟩)
    | isFalse hn =>
      apply List.mem_append_right
      apply discarded_mem bad n r (by omega) (by omega) (by omega)
      rcases Classical.em (r.x∈bad) with x | x
      · exact Or.inl x
      rcases Classical.em (r.y∈bad) with y | y
      · exact Or.inr (Or.inl y)
      rcases Classical.em (r.z∈bad) with z | z
      · exact Or.inr (Or.inr z)
      exact False.elim (hn (decide_eq_true ⟨x,y,z⟩))
  have le := distinct.length_le_of_subset sub
  rw [List.length_append,discarded_length] at le
  have allcap : all.length≤2*H+1+bad.length*(3*((n+1)*(n+1))) := by omega
  have lower := CubicComparatorSamples.all_mass scales W (fun s hs => ⟨(size s hs).1,(size s hs).2.1⟩)
  exact Nat.le_trans lower (Nat.mul_le_mul_left 150 allcap)

end Erdos41.CubicComparatorTrimming
#print axioms Erdos41.CubicComparatorTrimming.ledger

