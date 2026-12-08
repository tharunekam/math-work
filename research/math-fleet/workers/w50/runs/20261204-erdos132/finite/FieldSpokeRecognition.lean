module
prelude
public import FieldSpoke
public section

namespace Erdos132.FieldSpoke
open Erdos132.FourCoefficient

/-- A field calculation with a single new numerator extracts its complete colour word. -/
theorem identify_of_one_new {radii ys : List V} {new : V} (nonzero : zero∉ys)
    (attained : new∈ys) (fresh : new∉radii)
    (unique : ∀ z∈ys, z∉radii → z=new) :
    identify radii ys = .star (encode (labels radii ys)) new := by
  have hzero : ys.any (fun v => decide (v=zero)) = false := by
    apply List.any_eq_false.mpr
    intro v hv
    simp only [decide_eq_true_eq]
    intro e
    exact nonzero (e ▸ hv)
  have hn : new∈ys.filter (fun v => decide (v∉radii)) :=
    List.mem_filter.mpr ⟨attained,by simpa using fresh⟩
  unfold identify
  rw [hzero]
  cases eq : ys.filter (fun v => decide (v∉radii)) with
  | nil =>
    rw [eq] at hn
    cases hn
  | cons a rest =>
    have single (v : V) (hv : v∈a::rest) : v=new := by
      rw [←eq] at hv
      obtain ⟨inside,outside⟩ := List.mem_filter.mp hv
      exact unique v inside (of_decide_eq_true outside)
    have ha := single a (by simp)
    subst a
    have htail : rest.all (fun v => decide (v=new))=true := by
      apply List.all_eq_true.mpr
      intro v hv
      exact decide_eq_true (single v (List.mem_cons_of_mem _ hv))
    simp [htail]

/-- If the evaluated distances of a disjoint exterior point use the old radii and a
single new radius, the numerical algorithm returns that point's word and the numerator
of its new radius. Faithfulness is needed only among these finitely many reduced vectors. -/
theorem identify_of_realization {α : Type} (value : V → α) {radii ys : List V} {D : α}
    (nonzero : zero∉ys) (different : D∉radii.map value) (hit : ∃ z∈ys, value z=D)
    (allowed : ∀ z∈ys, value z∈radii.map value ∨ value z=D)
    (faithful : ∀ z∈ys, ∀ w∈radii++ys, value z=value w → z=w) :
    ∃ z∈ys, value z=D ∧ identify radii ys = .star (encode (labels radii ys)) z := by
  obtain ⟨z,hz,hD⟩ := hit
  have fresh : z∉radii := by
    intro h
    apply different
    exact List.mem_map.mpr ⟨z,h,hD⟩
  refine ⟨z,hz,hD,identify_of_one_new nonzero hz fresh ?_⟩
  intro w hw outside
  rcases allowed w hw with old|new
  · obtain ⟨v,hv,e⟩ := List.mem_map.mp old
    have eq := faithful w hw v (List.mem_append_left _ hv) e.symm
    exact False.elim (outside (eq.symm ▸ hv))
  · exact faithful w hw z (List.mem_append_right _ hz) (new.trans hD.symm)

end Erdos132.FieldSpoke
#print axioms Erdos132.FieldSpoke.identify_of_one_new
#print axioms Erdos132.FieldSpoke.identify_of_realization
