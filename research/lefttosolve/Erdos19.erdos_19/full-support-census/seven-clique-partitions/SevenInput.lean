import SevenEnumerate
import Init.Data.Nat.Bitwise.Lemmas
namespace E19Seven

inductive Fits : List Nat → List Nat → Prop
  | nil : Fits [] []
  | cons {n d ds ns} : 3≤n+d → n+d≤5 → Fits ns ds → Fits (n::ns) (d::ds)

theorem private_choices_complete {degrees counts : List Nat} (h : Fits degrees counts) :
    counts∈privateChoices degrees := by
  induction h with
  | nil => simp [privateChoices]
  | @cons n d ds ns lo hi _ ih =>
    apply List.mem_flatMap.mpr
    refine ⟨d,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos lo]
    exact List.mem_map.mpr ⟨ds,ih,rfl⟩

theorem site_choices_complete {allowed selected : List Nat} (used : Nat)
    (sub : selected.Sublist allowed)
    (safe : ∀ x∈selected, used &&& x = 0)
    (separate : selected.Pairwise (fun a b => a &&& b = 0)) :
    selected∈siteChoices allowed used selected.length := by
  induction sub generalizing used with
  | slnil => simp [siteChoices]
  | @cons ls rs a h ih =>
    cases ls with
    | nil => simp [siteChoices]
    | cons x xs =>
      apply List.mem_append.mpr
      exact Or.inr (ih used safe separate)
  | @cons_cons xs ys a h ih =>
    have zero := safe a (by simp)
    have sep := List.pairwise_cons.mp separate
    have newSafe (x : Nat) (hx : x∈xs) : (used ||| a) &&& x=0 := by
      rw [Nat.and_or_distrib_right,safe x (by simp [hx]),sep.1 x hx]
      rfl
    apply List.mem_append.mpr
    apply Or.inl
    have good : ((used &&& a)==0)=true := by simp [zero]
    rw [if_pos good]
    exact List.mem_map.mpr ⟨xs,ih (used ||| a) newSafe sep.2,rfl⟩

/-- Any valid choice of private-site counts and disjoint seventh-line sites
appears in the computed thirteen-column catalog for this labelled clique. -/
theorem plan_visited (core counts selected : List Nat)
    (hc : core∈cores) (fits : Fits (degrees core) counts)
    (sites : (baseSites core counts).length≤13)
    (costCap : spentCost core counts+2≤23)
    (select : selected.Sublist (options core counts))
    (dis : selected.Pairwise (fun a b => a &&& b=0))
    (lo : 3≤selected.length+outside core counts)
    (hi : selected.length+outside core counts≤5)
    (budget : spentCost core counts+cost (selected.length+outside core counts)≤23) :
    promoted core counts selected∈sevenColumns := by
  apply List.mem_flatMap.mpr
  refine ⟨core,hc,List.mem_flatMap.mpr ⟨counts,private_choices_complete fits,?_⟩⟩
  unfold classColumns
  rw [if_pos ⟨sites,costCap⟩]
  apply List.mem_flatMap.mpr
  refine ⟨selected.length,List.mem_range.mpr (by omega),?_⟩
  rw [if_pos ⟨lo,hi,budget⟩]
  apply List.mem_map.mpr
  exact ⟨selected,site_choices_complete 0 select (by simp) dis,rfl⟩

end E19Seven
#print axioms E19Seven.plan_visited
