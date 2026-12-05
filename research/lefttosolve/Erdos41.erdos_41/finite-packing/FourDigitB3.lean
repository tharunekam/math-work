module
prelude
public import FourDigitLanguage
public import PrefixTransplant

@[expose] public section
namespace Erdos41.FourDigitLanguage
open FourDigitProjections

theorem number_injective (p q : Point) (eq : number p=number q) : p=q := by
  have rel : [p].Perm [q] :=
    sum_unique [p] [q] (by decide) (by decide) (by simpa using eq)
  simpa using rel.subset (List.mem_cons_self : p ∈ [p])

private theorem preimage (u : List Nat) (h : ∀ x∈u, ∃ p, number p=x) :
    ∃ xs : List Point, xs.map number=u := by
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons x u ih =>
    obtain ⟨p,hp⟩:=h x (by simp)
    obtain ⟨xs,hxs⟩:=ih (fun z hz=>h z (List.mem_cons_of_mem _ hz))
    exact ⟨p::xs,by simp [hp,hxs]⟩

theorem b3 : PrefixTransplant.B3 (fun n=>∃ p : Point, number p=n) := by
  intro u v hu hv lu lv eq
  obtain ⟨xs,ex⟩:=preimage u hu
  obtain ⟨ys,ey⟩:=preimage v hv
  have nx : xs.length=3 := by simpa only [←ex,List.length_map] using lu
  have ny : ys.length=3 := by simpa only [←ey,List.length_map] using lv
  have sums : (xs.map number).sum=(ys.map number).sum := by rw [ex,ey,eq]
  simpa only [ex,ey] using (sum_unique xs ys (by omega) (by omega) sums).map number

end Erdos41.FourDigitLanguage
#print axioms Erdos41.FourDigitLanguage.b3
#print axioms Erdos41.FourDigitLanguage.number_injective
