import Mathlib

namespace Erdos132.DiameterBisector

open Finset

noncomputable def spokes (A : Finset ℝ) (a d : ℝ) : Finset ℝ :=
  A.filter (fun x => a^2+x^2=d^2)

noncomputable def starts (A : Finset ℝ) (d : ℝ) : Finset ℝ :=
  A.filter (fun x => x+d ∈ A)

theorem spokes_le_two (A : Finset ℝ) (a d : ℝ) : (spokes A a d).card ≤ 2 := by
  classical
  by_cases ne : (spokes A a d).Nonempty
  · obtain ⟨z,hz⟩ := ne
    have zsq : a^2+z^2=d^2 := (Finset.mem_filter.mp hz).2
    have sub : spokes A a d ⊆ {z,-z} := by
      intro y hy
      have ysq : a^2+y^2=d^2 := (Finset.mem_filter.mp hy).2
      have eq : y^2=z^2 := by linarith
      simpa only [mem_insert,mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp eq
    calc
      _ ≤ ({z,-z} : Finset ℝ).card := card_le_card sub
      _ ≤ 2 := by
        by_cases h : z=0
        · simp [h]
        · have nz : z ≠ -z := by intro he; apply h; linarith
          simp [nz]
  · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [empty]

private theorem starts_lt (A : Finset ℝ) (d : ℝ) (dp : 0<d) (ne : A.Nonempty) :
    (starts A d).card < A.card := by
  classical
  let z := A.max' ne
  have hz : z∈A := A.max'_mem ne
  have out : z∉starts A d := by
    intro m
    have zm : z+d∈A := (Finset.mem_filter.mp m).2
    have bound : z+d≤z := A.le_max' _ zm
    linarith
  apply Finset.card_lt_card
  exact lt_of_le_of_ne (Finset.filter_subset _ _) (by
    intro eq
    apply out
    simpa only [eq] using hz)

/-- A strict local surplus on the bisector of the diameter tips forces the
physical four-site diamond. The positive diameter is 2*a. -/
theorem surplus_is_diamond (A : Finset ℝ) {a d : ℝ} (ap : 0<a) (dp : 0<d)
    (diam : ∀ x∈A, ∀ y∈A, |x-y|≤2*a)
    (surplus : A.card+2 < (starts A d).card+2*(spokes A a d).card) :
    A.card=2 ∧ 3*d^2=4*a^2 ∧ ∃ x∈A, x+d∈A ∧ 2*x = -d := by
  classical
  have ne : A.Nonempty := by
    by_contra bad
    have h := Finset.not_nonempty_iff_eq_empty.mp bad
    simp [h,starts,spokes] at surplus
  have sc := spokes_le_two A a d
  have lc := starts_lt A d dp ne
  have ss : (spokes A a d).card=2 := by omega
  have ls : (starts A d).card+1=A.card := by omega
  have many : 1 < (spokes A a d).card := by omega
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp many
  have eu : a^2+u^2=d^2 := (Finset.mem_filter.mp hu).2
  have ev : a^2+v^2=d^2 := (Finset.mem_filter.mp hv).2
  have squares : u^2=v^2 := by linarith
  have opp := (sq_eq_sq_iff_eq_or_eq_neg.mp squares).resolve_left uv
  have un : u ≠ 0 := by intro zero; apply uv; linarith
  have short : a<d := by nlinarith [sq_pos_of_ne_zero un]
  let S := starts A d
  let U := S.image (fun y => y+d)
  have dis : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro y hy m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    have base : x∈A := (Finset.mem_filter.mp hx).1
    have last : x+d+d∈A := (Finset.mem_filter.mp hy).2
    have bound := (abs_le.mp (diam _ last _ base)).2
    linarith
  have sub : S ∪ U ⊆ A := by
    intro y hy
    rcases Finset.mem_union.mp hy with left | right
    · exact (Finset.mem_filter.mp left).1
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp right
      exact (Finset.mem_filter.mp hx).2
  have uu : U.card=S.card := by
    apply Finset.card_image_of_injective
    intro x y eq
    exact add_right_cancel eq
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis,uu] at bound
  change (starts A d).card+(starts A d).card ≤ A.card at bound
  have subS : spokes A a d ⊆ A := Finset.filter_subset _ _
  have sizeS := Finset.card_le_card subS
  have size : A.card=2 := by omega
  have same : spokes A a d=A := Finset.eq_of_subset_of_card_le subS (by omega)
  have pos : (starts A d).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := pos
  have xA : x∈A := (Finset.mem_filter.mp hx).1
  have yA : x+d∈A := (Finset.mem_filter.mp hx).2
  have hm : x∈spokes A a d := by rw [same]; exact xA
  have hn : x+d∈spokes A a d := by rw [same]; exact yA
  have sx : a^2+x^2=d^2 := (Finset.mem_filter.mp hm).2
  have sy : a^2+(x+d)^2=d^2 := (Finset.mem_filter.mp hn).2
  have eq : d*(2*x+d)=0 := by linear_combination sy-sx
  have eqn := (mul_eq_zero.mp eq).resolve_left (ne_of_gt dp)
  have xd : x= -(d/2) := by linarith
  have metric : 3*d^2=4*a^2 := by rw [xd] at sx; nlinarith
  exact ⟨size,metric,x,xA,yA,by linarith⟩

theorem sixth_root_on_signs {B : Type*} [CommRing B] {u : B}
    (cycl : u^2-u+1=0) (sg : u^2=1) : (3:B)=0 := by
  have val : u=2 := by linear_combination sg-cycl
  rw [val] at sg
  linear_combination sg

#print axioms spokes_le_two
#print axioms surplus_is_diamond
#print axioms sixth_root_on_signs

end Erdos132.DiameterBisector
