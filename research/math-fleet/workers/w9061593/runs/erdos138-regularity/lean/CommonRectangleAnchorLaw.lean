import Mathlib

namespace E138Regularity.Higher

private theorem sum_rect_outputs {X G:Type*} [AddCommGroup G] (s:Multiset X)
    (f g h k:X→G) :
    (s.map (fun x=>f x-g x-h x+k x)).sum=
      (s.map f).sum-(s.map g).sum-(s.map h).sum+(s.map k).sum := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s ih=>
    simp only [Multiset.map_cons,Multiset.sum_cons,ih]
    abel

/-- Along a common physical rectangle, its signed output has precisely the
original order, even though the four original row laws may use different maps. -/
theorem common_rectangle_anchor_freiman {X G:Type*} [AddCommGroup X] [AddCommGroup G]
    {m:ℕ} {A:Set X} (f g h k:X→G)
    (hf:IsAddFreimanHom m A Set.univ f) (hg:IsAddFreimanHom m A Set.univ g)
    (hh:IsAddFreimanHom m A Set.univ h) (hk:IsAddFreimanHom m A Set.univ k) :
    IsAddFreimanHom m A Set.univ (fun x=>f x-g x-h x+k x) := by
  refine ⟨fun _ _=>Set.mem_univ _,?_⟩
  intro s t hs ht sc tc eq
  rw [sum_rect_outputs,sum_rect_outputs,hf.map_sum_eq_map_sum hs ht sc tc eq,
    hg.map_sum_eq_map_sum hs ht sc tc eq,hh.map_sum_eq_map_sum hs ht sc tc eq,hk.map_sum_eq_map_sum hs ht sc tc eq]

/-- Independently moving every rectangle origin keeps the balanced equation
when all replacements have exactly their own anchor's output. -/
theorem independent_rectangle_replacements {I G:Type*} [Fintype I] [AddCommGroup G]
    (a b a' b':I→G) (pa:∀ i,a' i=a i) (pb:∀ i,b' i=b i)
    (balance:(∑ i,a i)=∑ i,b i) : (∑ i,a' i)=∑ i,b' i := by
  simpa only [pa,pb] using balance

end E138Regularity.Higher
