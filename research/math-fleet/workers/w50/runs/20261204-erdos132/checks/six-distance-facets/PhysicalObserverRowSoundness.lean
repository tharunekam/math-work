import PhysicalObserverSpokeTrace

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (PointBox Represents stride metric)
open Erdos132.ObserverCharts (Point dist2)

theorem map_vertices {α : Type} (f : Nat → α) (i : Nat) (hi : i<7) (z : α) :
    (vertices.map f).getD i z=f i := by
  simp [vertices,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

theorem seed_point_rep (F : Frame) (S : Seed) 
    (p : Nat → Point) (w : Point) (c : Nat → Nat) (r : Nat → ℝ)
    (geom : ∀ i, i<7 → Represents stride (atPoint F i) (p i))
    (palette : ∀ k, k<6 → Rep stride (radius F k) (r k))
    (sizes : ∀ i, i<7 → c i<6)
    (edge : ∀ i, i<7 → dist2 w (p i)=r (c i))
    (a : S.indices.1<7) (b : S.indices.2.1<7) (d : S.indices.2.2<7)
    (sa : c S.indices.1=S.colors.1) (sb : c S.indices.2.1=S.colors.2.1)
    (sd : c S.indices.2.2=S.colors.2.2) (common : S.common=true → S.colors=(5,5,5))
    (away : ObserverInterval.outsideZero
      (ObserverInterval.det stride (atPoint F S.indices.1) (atPoint F S.indices.2.1)
        (atPoint F S.indices.2.2))=true)
    (xy : ((seedPoint F S).1.ok && (seedPoint F S).2.ok)=true) :
    Represents stride (seedPoint F S) w := by
  let pt:=seedPoint F S
  have atA : dist2 w (p S.indices.1)=r S.colors.1 := (edge _ a).trans (congrArg r sa)
  have atB : dist2 w (p S.indices.2.1)=r S.colors.2.1 := (edge _ b).trans (congrArg r sb)
  have atD : dist2 w (p S.indices.2.2)=r S.colors.2.2 := (edge _ d).trans (congrArg r sd)
  have radA:=palette S.colors.1 (sa ▸ sizes _ a)
  have radB:=palette S.colors.2.1 (sb ▸ sizes _ b)
  have radD:=palette S.colors.2.2 (sd ▸ sizes _ d)
  obtain ⟨xok,yok⟩:=Bool.and_eq_true_iff.mp xy
  have atPt : Represents stride pt w := by
    cases h : S.common with
    | true =>
      have e:=common h
      simp only [e] at atA atB atD
      simp only [pt,seedPoint,h,if_true] at xok yok ⊢
      apply ObserverInterval.cramer_rep (by decide : 0<stride) (geom _ a) (geom _ b) (geom _ d)
        (zero_rep stride) (zero_rep stride) (zero_rep stride) _ _ away xok yok
      · simp only [atA,atB,sub_self]
      · simp only [atA,atD,sub_self]
    | false =>
      simp only [pt,seedPoint,h,Bool.false_eq_true,if_false] at xok yok ⊢
      exact ObserverInterval.cramer_rep (by decide : 0<stride) (geom _ a) (geom _ b) (geom _ d)
        radA radB radD (by rw [atA,atB]) (by rw [atA,atD]) away xok yok
  exact atPt

theorem seed_follows_positions (F : Frame) (S : Seed) (allowed : List Nat)
    (p : Nat → Point) (w : Point) (c : Nat → Nat) (r : Nat → ℝ)
    (geom : ∀ i, i<7 → Represents stride (atPoint F i) (p i))
    (palette : ∀ k, k<6 → Rep stride (radius F k) (r k))
    (sizes : ∀ i, i<7 → c i<6)
    (edge : ∀ i, i<7 → dist2 w (p i)=r (c i))
    (a : S.indices.1<7) (b : S.indices.2.1<7) (d : S.indices.2.2<7)
    (sa : c S.indices.1=S.colors.1) (sb : c S.indices.2.1=S.colors.2.1)
    (sd : c S.indices.2.2=S.colors.2.2) (common : S.common=true → S.colors=(5,5,5))
    (away : ObserverInterval.outsideZero
      (ObserverInterval.det stride (atPoint F S.indices.1) (atPoint F S.indices.2.1)
        (atPoint F S.indices.2.2))=true)
    (mode : S.common=decide (3≤(appendColors c 7 0 0 0).2)) (grade : seedRows F allowed S=true) :
    (appendColors c 7 0 0 0).1 ∈ allowed := by
  let pt:=seedPoint F S
  let v:=metric stride pt (atPoint F S.indices.1)
  let ds:=vertices.map (fun i=>metric stride pt (atPoint F i))
  let validXY:=pt.1.ok && pt.2.ok
  let sample:=ds.all (fun box=>box.ok)
  have rule : seedRows F allowed S =
    if !validXY then false else if !v.ok then false else if disjoint v (radius F S.colors.1) then true
    else if !sample then false else traceRows F S ds allowed 7 0 0 0 (radius F 5) := rfl
  have xy : validXY=true := by
    cases h : validXY with
    | false => simp [rule,h] at grade
    | true => rfl
  have atA : dist2 w (p S.indices.1)=r S.colors.1 := (edge _ a).trans (congrArg r sa)
  have radA:=palette S.colors.1 (sa ▸ sizes _ a)
  have atPt : Represents stride pt w := seed_point_rep F S p w c r geom palette sizes edge a b d sa sb sd common away xy
  have vo : v.ok=true := by
    cases z : v.ok with
    | false => simp [rule,xy,z] at grade
    | true => rfl
  have vr:=ObserverInterval.metric_rep (by decide : 0<stride) atPt (geom _ a) vo
  rw [atA] at vr
  have ov : disjoint v (radius F S.colors.1)=false:=disjoint_false vr radA
  have validated : sample=true := by
    cases z : sample with
    | false => simp [rule,xy,vo,ov,z] at grade
    | true => rfl
  have traced : traceRows F S ds allowed 7 0 0 0 (radius F 5)=true := by
    simpa [rule,xy,vo,ov,validated] using grade
  have radii (i : Nat) (hi : i<7) : Rep stride (ds.getD i zero) (r (c i)) := by
    have mem : metric stride pt (atPoint F i)∈ds :=
      List.mem_map_of_mem (List.mem_range.mpr hi)
    have ok:=List.all_eq_true.mp validated _ mem
    have hv:=ObserverInterval.metric_rep (by decide : 0<stride) atPt (geom i hi) ok
    rw [edge i hi] at hv
    simpa only [ds,map_vertices _ i hi] using hv
  apply complete_trace F S ds allowed c (r 5) 7 0 0 0 _ traced _ _ (palette 5 (by decide)) mode
  · intro j _ hj
    have h : fixed S j (c j)=true := by
      by_cases e0 : j=S.indices.1
      · simp [fixed,e0,sa]
      · by_cases e1 : j=S.indices.2.1
        · simp [fixed,e0,e1,sb]
        · by_cases e2 : j=S.indices.2.2
          · simp [fixed,e0,e1,e2,sd]
          · simp [fixed,e0,e1,e2]
    exact options_of_metric (sizes j hj) h (radii j hj) (palette _ (sizes j hj))
  · intro j _ hj eq
    simpa only [eq] using radii j hj

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.seed_follows_positions
