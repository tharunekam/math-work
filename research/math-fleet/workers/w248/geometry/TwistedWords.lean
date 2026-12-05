import ScalarWords
import Mathlib.Tactic.Group

namespace CayleyGrowth.TwistedWords

open MO515077.ScalarWords

variable {G : Type*} [Group G]

private theorem split_member {a : G} {w : List G} (ha : a ∈ w) :
    ∃ p q, w = p ++ a :: q := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact ⟨[],w,rfl⟩
    · obtain ⟨p,q,hq⟩ := ih h
      exact ⟨b::p,q,by simp [hq]⟩

private theorem conjugate_product (z : G) (w : List G) :
    (w.map (fun x => z*x*z⁻¹)).prod = z*w.prod*z⁻¹ := by
  induction w with
  | nil => simp
  | cons x w ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    group

theorem conjugate_spelling {A : G → Prop} {z y : G} {d : Nat}
    (closed : ∀ x, A x → A (z*x*z⁻¹)) (h : Spells A y d) :
    Spells A (z*y*z⁻¹) d := by
  obtain ⟨w,hw,ha,hy⟩ := h
  refine ⟨w.map (fun x => z*x*z⁻¹),by simpa only [List.length_map] using hw,?_,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    exact closed v (ha v hv)
  · rw [conjugate_product,hy]

/-- Rotate the suffix across a normalized endpoint. This preserves the chosen
final occurrence even when the endpoint is not central. -/
theorem delete_occurrence {A : G → Prop} {z a : G} {w : List G}
    (letters : ∀ x ∈ w, A x) (word : w.prod = z)
    (closed : ∀ x, A x → A (z*x*z⁻¹)) (occurs : a ∈ w) :
    ∃ d, w.length = d+1 ∧ Spells A (z*a⁻¹) d := by
  obtain ⟨p,q,rfl⟩ := split_member occurs
  have hw : (p.prod*a)*q.prod=z := by
    simpa [List.prod_append,mul_assoc] using word
  have left : p.prod*a=z*q.prod⁻¹ := by rw [←hw]; group
  let shifted := q.map (fun x => z*x*z⁻¹) ++ p
  have hr : shifted.prod*a=z := by
    change (q.map (fun x => z*x*z⁻¹) ++ p).prod*a=z
    rw [List.prod_append,conjugate_product,mul_assoc,left]
    group
  refine ⟨shifted.length, ?_, ⟨shifted,rfl,?_,?_⟩⟩
  · simp [shifted] <;> omega
  · intro x hx
    change x ∈ q.map (fun y => z*y*z⁻¹) ++ p at hx
    rcases List.mem_append.mp hx with hq | hp
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      exact closed y (letters y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
    · exact letters x (List.mem_append_left _ hp)
  · rw [←hr]
    group

theorem both_predecessors {A : G → Prop} {z a : G} {w : List G}
    (letters : ∀ x ∈ w, A x) (word : w.prod=z)
    (closed : ∀ x, A x → A (z*x*z⁻¹))
    (flip : z*a*z⁻¹=a⁻¹) (occurs : a ∈ w) :
    ∃ d, w.length=d+1 ∧ Spells A (z*a⁻¹) d ∧ Spells A (z*a) d := by
  obtain ⟨d,hd,hm⟩ := delete_occurrence letters word closed occurs
  have hp := conjugate_spelling closed hm
  have he : z*(z*a⁻¹)*z⁻¹=z*a := by
    calc
      _ = z*(z*a*z⁻¹)⁻¹ := by group
      _ = _ := by rw [flip,inv_inv]
  exact ⟨d,hd,hm,he ▸ hp⟩

theorem neighbor_lower_bound {A : G → Prop} {z a : G} {d j : Nat}
    (minimal : ∀ i, Spells A z i → d+1 ≤ i)
    (ha : A a) (pred : Spells A (z*a⁻¹) j) : d ≤ j := by
  obtain ⟨w,hw,letters,hy⟩ := pred
  have extended : Spells A z (j+1) := by
    refine ⟨w++[a],by simp [hw],?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact letters x h
      · have hx : x=a := by simpa using h
        simpa only [hx] using ha
    · rw [List.prod_append,hy]
      simp
  have hm := minimal (j+1) extended
  omega

end CayleyGrowth.TwistedWords

#print axioms CayleyGrowth.TwistedWords.delete_occurrence
#print axioms CayleyGrowth.TwistedWords.both_predecessors
#print axioms CayleyGrowth.TwistedWords.neighbor_lower_bound
