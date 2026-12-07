import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped Pointwise
open Classical

private theorem sum_of_pointwise_differences {X H:Type*} [AddCommGroup H]
    (F L R:X→H) (s:Multiset X) (h:∀ x∈s, F x=L x-R x) :
    (s.map F).sum=(s.map L).sum-(s.map R).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have tail := ih (fun x hx=> h x (by simp [hx]))
    simp only [Multiset.map_cons,Multiset.sum_cons,ha,tail]
    abel

/-- Passing from S to S-S halves the available Freiman order. The resulting
map agrees with f(a)-f(b) for every representation, not just the selected pair. -/
theorem freiman_difference_lift {G H:Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    (S:Finset G) (f:G→H) (k:ℕ) (hk:1≤k)
    (law:IsAddFreimanHom (k+k) (S:Set G) Set.univ f) :
    ∃ g:G→H, IsAddFreimanHom k ((S-S):Set G) Set.univ g ∧
      ∀ a∈S, ∀ b∈S, g (a-b)=f a-f b := by
  classical
  let good (x:G) (ab:G×G) := ab.1∈S ∧ ab.2∈S ∧ ab.1-ab.2=x
  let rep (x:G) : G×G := if hit:∃ ab,good x ab then Classical.choose hit else (0,0)
  have cert (x:G) (hx:x∈S-S) : good x (rep x) := by
    obtain ⟨a,ha,b,hb,e⟩ := Finset.mem_sub.mp hx
    have yes : ∃ ab,good x ab := ⟨(a,b),ha,hb,e⟩
    simpa only [rep,dif_pos yes] using Classical.choose_spec yes
  let L (x:G) := (rep x).1
  let R (x:G) := (rep x).2
  let g (x:G) := f (L x)-f (R x)
  have law2 : IsAddFreimanHom 2 (S:Set G) Set.univ f :=
    IsAddFreimanHom.mono (by omega) law
  have agree (a:G) (ha:a∈S) (b:G) (hb:b∈S) : g (a-b)=f a-f b := by
    have hh := cert (a-b) (Finset.sub_mem_sub ha hb)
    exact sub_eq_sub_iff_add_eq_add.mpr
      ((isAddFreimanHom_two.mp law2).2 _ hh.1 _ hb _ ha _ hh.2.1
        (sub_eq_sub_iff_add_eq_add.mp hh.2.2))
  refine ⟨g,⟨fun _ _=>Set.mem_univ _,?_⟩,agree⟩
  intro s t hs ht sc tc eq
  let make (s t:Multiset G) := s.map L+t.map R
  have supported (s t:Multiset G)
      (hs:∀ ⦃z⦄, z∈s → z∈S-S) (ht:∀ ⦃z⦄, z∈t → z∈S-S) :
      ∀ ⦃z⦄, z∈make s t → z∈S := by
    intro z hz
    rcases Multiset.mem_add.mp hz with hz|hz
    · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
      exact (cert x (hs hx)).1
    · obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
      exact (cert x (ht hx)).2.1
  have inputSum (w:Multiset G) (hw:∀ ⦃z⦄, z∈w → z∈S-S) :
      w.sum=(w.map L).sum-(w.map R).sum := by
    simpa using sum_of_pointwise_differences id L R w (fun x hx=>(cert x (hw hx)).2.2.symm)
  have e : (make s t).sum=(make t s).sum := by
    change (s.map L+t.map R).sum=(t.map L+s.map R).sum
    simp only [Multiset.sum_add]
    apply sub_eq_sub_iff_add_eq_add.mp
    exact (inputSum s hs).symm.trans (eq.trans (inputSum t ht))
  have kept := law.map_sum_eq_map_sum (supported s t hs ht) (supported t s ht hs)
    (by simp [make,sc,tc]) (by simp [make,sc,tc]) e
  have out (w:Multiset G) :
      (w.map g).sum=(w.map (f∘L)).sum-(w.map (f∘R)).sum :=
    sum_of_pointwise_differences g _ _ w (fun _ _ => rfl)
  rw [out,out]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [make,Multiset.map_add,Multiset.map_map,Multiset.sum_add] using kept

end E138Regularity.Higher