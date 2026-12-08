import ConicGenericPairSoundness

namespace Erdos132.ConicGeneric
open Erdos132.ConicFrame (Diagram)
open Erdos132.RealRootCover (Coeffs val)

private theorem nonzero_determinant (C : Diagram) (G : Group) (bad : List Coeffs) (t : ℝ)
    (cert : checked C bad G) (free : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (e : Entry) (member : e∈G.sites) : val t e.chart.det≠0 := by
  obtain ⟨i,h,eq⟩:=List.getElem_of_mem member
  have found : G.sites[i]?=some e:=(List.getElem?_eq_some_iff).mpr ⟨h,eq⟩
  have row:=List.all_eq_true.mp cert.2.2.1 i (List.mem_range.mpr h)
  rw [found] at row
  cases hr : G.dets[i]? with
  | none => simp [hr] at row
  | some r =>
    simp only [hr,Bool.and_eq_true_iff] at row
    exact nonzero_guard t bad _ r free row.1 row.2

private theorem incompatible_pair (C : Diagram) (G : Group) (bad : List Coeffs) (t : ℝ)
    (cert : checked C bad G) (free : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (p : Nat × Nat) (member : p∈G.pairs) (a b : Entry)
    (first : (G.sites.filter survivor)[p.1]?=some a)
    (second : (G.sites.filter survivor)[p.2]?=some b) : val t (incompatible C a b)≠0 := by
  obtain ⟨i,h,eq⟩:=List.getElem_of_mem member
  have found : G.pairs[i]?=some p:=(List.getElem?_eq_some_iff).mpr ⟨h,eq⟩
  have row:=List.all_eq_true.mp cert.2.2.2.1 i (List.mem_range.mpr h)
  rw [found] at row
  cases hr : G.differences[i]? with
  | none => simp [hr] at row
  | some r =>
    simp only [hr,first,second,Bool.and_eq_true_iff] at row
    exact nonzero_guard t bad _ r free row.1 row.2

/-- Four distinct actual centers measured with a single sixth radius cannot
fit any of the nine validated generic Cramer tables. -/
theorem four_physical_impossible (C : Diagram) (G : Group) (bad : List Coeffs)
    (t z : ℝ) (X Y : Fin 4 → ℝ) (cert : checked C bad G)
    (valid : G.sites.all (entryOK C)=true)
    (free : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (positive : 0<z) (distinct : ∀ h,h<5 → z≠val t (radius C h))
    (separate : ∀ a b,X a=X b → Y a=Y b → a=b)
    (covered : ∀ a,∃ e∈G.sites,Measures C e.chart.word t z (X a) (Y a)) : False := by
  classical
  let possible:=G.sites.filter survivor
  have pick (a : Fin 4) :
      ∃ i : Fin possible.length,Measures C possible[i.val].chart.word t z (X a) (Y a) := by
    obtain ⟨e,mem,measures⟩:=covered a
    have verify:=List.all_eq_true.mp valid e mem
    have det:=nonzero_determinant C G bad t cert free e mem
    have ok:=survives C e t z _ _ verify det positive distinct measures
    have member : e∈possible:=List.mem_filter.mpr ⟨mem,ok⟩
    obtain ⟨i,hi,atIndex⟩:=List.getElem_of_mem member
    exact ⟨⟨i,hi⟩,by simpa only [atIndex] using measures⟩
  let f:=fun a=>(pick a).choose
  let E:=fun a : Fin 4=>possible[(f a).val]
  have mem (a) : E a∈G.sites:= (List.mem_filter.mp (List.getElem_mem (l:=possible) (f a).isLt)).1
  have grade (a) : entryOK C (E a)=true:=List.all_eq_true.mp valid _ (mem a)
  have get (a) : possible[(f a).val]?=some (E a):=List.getElem?_eq_some_iff.mpr ⟨(f a).isLt,rfl⟩
  have measure (a) : Measures C (E a).chart.word t z (X a) (Y a):=(pick a).choose_spec
  apply four_indices_impossible possible.length G.pairs cert.2.2.2.2 f
  · intro a b eq
    have same : E b=E a:=congrArg (fun i : Fin possible.length=>possible[i.val]) eq.symm
    have ma:=measure a
    have mb:=measure b
    rw [same] at mb
    have c₁:=(Bool.and_eq_true_iff.mp (grade a)).1
    have xy:=coordinates_of_chart C (E a).chart t z _ _ c₁ ma
    have uv:=coordinates_of_chart C (E a).chart t z _ _ c₁ mb
    have nz:=nonzero_determinant C G bad t cert free _ (mem a)
    exact separate a b (mul_left_cancel₀ nz (xy.1.trans uv.1.symm))
      (mul_left_cancel₀ nz (xy.2.trans uv.2.symm))
  · intro a b _
    cases h : clashAt G.pairs (f a) (f b) with
    | false => rfl
    | true =>
      obtain ⟨p,member,key⟩:=List.any_eq_true.mp h
      rcases of_decide_eq_true key with ab|ba
      · have nz:=incompatible_pair C G bad t cert free p member (E a) (E b)
          (by rw [ab.1]; exact get a) (by rw [ab.2]; exact get b)
        exact False.elim (nz (compatible_measurements C _ _ t z _ _ _ _ (grade a) (grade b) (measure a) (measure b)))
      · have nz:=incompatible_pair C G bad t cert free p member (E b) (E a)
          (by rw [ba.1]; exact get b) (by rw [ba.2]; exact get a)
        exact False.elim (nz (compatible_measurements C _ _ t z _ _ _ _ (grade b) (grade a) (measure b) (measure a)))

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.four_physical_impossible
