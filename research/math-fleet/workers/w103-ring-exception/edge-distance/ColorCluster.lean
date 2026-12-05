import FamilyUnion

/-! A row coloring with fewer than t/(g-1) colors has g distinct rows
with the same assigned color. -/
namespace Ramsey552.ColorCluster
open FamilyUnion

private theorem single {B:Type u} [DecidableEq B] (xs:List B) (x:B) (nd:xs.Nodup):
    xs.countP (fun y=>decide (x=y))=if x∈xs then 1 else 0:=by
  induction xs with
  | nil=>simp
  | cons a xs ih=>
    have both:=List.nodup_cons.mp nd
    by_cases eq:x=a
    · subst a;simp [ih both.2,both.1]
    · simp [eq,ih both.2]

theorem find {g r t:Nat} (tag:Fin t→Fin r) (many:r*(g-1)<t):
    ∃ (c:Fin r) (ys:List (Fin t)),ys.Nodup ∧ ys.length=g ∧ ∀y,y∈ys→tag y=c:=by
  let rows:=List.finRange t
  let cs:=List.finRange r
  let group (c:Fin r):=rows.filter (fun i=>decide (tag i=c))
  have count (c:Fin r):(group c).length=sum rows (fun i=>val (decide (tag i=c))):=by
    rw [←FamilyUnion.count,List.countP_eq_length_filter]
  have one (i:Fin t):sum cs (fun c=>val (decide (tag i=c)))=1:=by
    rw [←FamilyUnion.count,single cs _ (List.nodup_finRange _)]
    simp [cs]
  have total:sum cs (fun c=>(group c).length)=t:=by
    simp only [count,commute cs rows,one,constant,rows,List.length_finRange,Nat.mul_one]
  have found:∃ c,g≤(group c).length:=by
    apply Classical.byContradiction
    intro absent
    have bound (c:Fin r) (_:c∈cs):(group c).length≤g-1:=by
      have no:¬g≤(group c).length:=fun h=>absent ⟨c,h⟩
      omega
    have bad:=sum_le cs bound
    rw [total,constant] at bad
    change t≤(List.finRange r).length*(g-1) at bad
    simp only [List.length_finRange] at bad
    omega
  obtain ⟨c,cap⟩:=found
  refine ⟨c,(group c).take g,?_,by simp [List.length_take,cap],?_⟩
  · exact ((List.nodup_finRange t).filter _).sublist (List.take_sublist _ _)
  · intro x hx
    have mem:x∈group c:=List.mem_of_mem_take hx
    exact of_decide_eq_true (List.mem_filter.mp mem).2

#print axioms find
end Ramsey552.ColorCluster
