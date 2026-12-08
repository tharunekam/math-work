import GramProjectionArithmeticSoundness

namespace Erdos132.GramProjection
open Erdos132.RoundedInterval
open Erdos132.PlanarGram (Plane sqDist)

/-- Every true plane realization included by the dyadic hue intervals fits one
of the declared oriented coordinate boxes. Its full squared metric is preserved
by the chosen normalized chart. -/
theorem realized_coordinates (P : Packet) (s : List Nat) (sites : Nat → Plane)
    (hd : 0<P.den) (base : sqDist (sites 0) (sites 1)≠0)
    (ranges : ∀ i j, i<7 → j<7 → Rep P.den (distance P.word (radiiOf P s) i j)
      (sqDist (sites i) (sites j)/sqDist (sites 0) (sites 1)))
    (accepted : accepts P s=true) :
    ∃ X Y : Nat → ℝ, X 0=0 ∧ Y 0=0 ∧ X 1=1 ∧ Y 1=0 ∧
      (∀ i j, (X i-X j)^2+(Y i-Y j)^2=sqDist (sites i) (sites j)/sqDist (sites 0) (sites 1)) ∧
      ∃ c : Nat → Int × Int, indices.map c ∈ P.centers ∧
        ∀ i, i<7 → ((c i).1:ℝ)-3≤10000000000*X i ∧ 10000000000*X i≤((c i).1:ℝ)+3 ∧
          ((c i).2:ℝ)-3≤10000000000*Y i ∧ 10000000000*Y i≤((c i).2:ℝ)+3 := by
  let d:=distance P.word (radiiOf P s)
  let x:=firstCoord P.den d
  let h:=height P.den d
  let p:=pivot h
  let y:=secondCoord P.den d x h p
  let pairs:=indices.flatMap fun i=>(List.range i).map (fun j=>(i,j))
  let c:=fun i=>(center P.den (x i),center P.den (y i))
  let val:=fun i j=>sqDist (sites i) (sites j)/sqDist (sites 0) (sites 1)
  let checkedH:=indices.all (fun i=>(h i).ok)
  let negative:=indices.any (fun i=>decide (upper (h i)<0))
  let checkedY:=indices.all (fun i=>(y i).ok)
  let checkedM:=pairs.all (fun t=>(restored P.den x y t.1 t.2).ok && (d t.1 t.2).ok)
  let mismatch:=pairs.any (fun t=>disjoint (restored P.den x y t.1 t.2) (d t.1 t.2))
  let nearby:=indices.all (fun i=>nearCenter P.den 10000000000 3 (c i).1 (x i) &&
    nearCenter P.den 10000000000 3 (c i).2 (y i))
  have computation : project P s =
      if !checkedH then .invalid else if negative then .negative else if !checkedY then .invalid
      else if !checkedM then .invalid else if mismatch then .mismatch else if !nearby then .invalid
      else .coordinates (indices.map c) := rfl
  have hg : checkedH=true := by
    cases he : checkedH with
    | false => simp [accepts,computation,he] at accepted
    | true => rfl
  have pin : p<7 := pivot_lt h
  obtain ⟨X,Y,x0,y0,x1,y1,yp,metric⟩:=LengthProjection.actual_chart sites 0 1 p base
  obtain ⟨eqx,eqh,eqy⟩:=LengthProjection.formulas X Y val 0 1 p x0 y0 x1 y1 yp metric
  have heights (i : Nat) (hi : i<7) : Rep P.den (x i) (X i) ∧ Rep P.den (h i) ((Y i)^2) :=
    height_contains hd (ranges 0 i (by decide) hi) (ranges 1 i (by decide) hi)
      (List.all_eq_true.mp hg i (List.mem_range.mpr hi)) (eqx i) (eqh i)
  have dp : (0:ℝ)<P.den := by exact_mod_cast hd
  have neg : negative=false := by
    apply List.any_eq_false.mpr
    intro i hi bad
    have negi : upper (h i)<0 := of_decide_eq_true bad
    have negreal : (upper (h i):ℝ)<0 := by exact_mod_cast negi
    exact (not_lt_of_ge ((mul_nonneg dp.le (sq_nonneg _)).trans (heights i (List.mem_range.mp hi)).2.2)) negreal
  have yg : checkedY=true := by
    cases he : checkedY with
    | false => simp [accepts,computation,hg,neg,he] at accepted
    | true => rfl
  have ybounds (i : Nat) (hi : i<7) : Rep P.den (y i) (Y i) := by
    apply second_contains hd (ranges 0 i (by decide) hi) (ranges 0 p (by decide) pin)
      (ranges i p hi pin) (heights i hi).1 (heights p pin).1 (heights i hi).2 (heights p pin).2
      (List.all_eq_true.mp yg i (List.mem_range.mpr hi))
    intro pos
    have rec := eqy (by rwa [←eqh p]) i
    have symm : val p i=val i p := by
      rw [←metric p i,←metric i p]
      ring
    simpa only [←eqh p,symm,add_comm (val 0 p) (val 0 i),mul_comm (X p) (X i)] using rec
  have mg : checkedM=true := by
    cases he : checkedM with
    | false => simp [accepts,computation,hg,neg,yg,he] at accepted
    | true => rfl
  have noMismatch : mismatch=false := by
    apply List.any_eq_false.mpr
    intro t ht
    obtain ⟨i,hi,js⟩:=List.mem_flatMap.mp ht
    obtain ⟨j,hj,e⟩:=List.mem_map.mp js
    subst t
    have i7 : i<7 := List.mem_range.mp hi
    have j7 : j<7 := (List.mem_range.mp hj).trans i7
    have realMetric := restored_contains hd (heights i i7).1 (ybounds i i7) (heights j j7).1
      (ybounds j j7) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp mg (i,j) ht)).1
    rw [metric i j] at realMetric
    exact fun bad=>Bool.noConfusion (bad.symm.trans (disjoint_false realMetric (ranges i j i7 j7)))
  have near : nearby=true := by
    cases he : nearby with
    | false => simp [accepts,computation,hg,neg,yg,mg,noMismatch,he] at accepted
    | true => rfl
  have member : indices.map c ∈ P.centers := by
    simpa [accepts,computation,hg,neg,yg,mg,noMismatch,near] using accepted
  refine ⟨X,Y,x0,y0,x1,y1,metric,c,member,?_⟩
  intro i hi
  obtain ⟨ax,ay⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp near i (List.mem_range.mpr hi))
  have bx:=nearCenter_rep hd (by decide) (heights i hi).1 ax
  have byy:=nearCenter_rep hd (by decide) (ybounds i hi) ay
  exact ⟨bx.1,bx.2,byy.1,byy.2⟩

end Erdos132.GramProjection
#print axioms Erdos132.GramProjection.realized_coordinates
