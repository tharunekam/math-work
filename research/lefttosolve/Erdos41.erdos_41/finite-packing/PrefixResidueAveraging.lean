module
prelude
public import Init

@[expose] public section
namespace Erdos41.PrefixResidueAveraging

def load {α : Type} (allows : α → Nat → Bool) : List α → Nat → Nat
  | [], _ => 0
  | c::cs, t => (if allows c t then 1 else 0)+load allows cs t

private theorem split_load {α : Type} (allows : α → Nat → Bool) (c : α)
    (cs : List α) (tags : List Nat) :
    (tags.map (load allows (c::cs))).sum=
      (tags.filter (allows c)).length+(tags.map (load allows cs)).sum := by
  induction tags with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    cases k : allows c t <;> simp [load,k] <;> omega

private theorem one (f : Nat → Bool) (tags : List Nat) (distinct : tags.Nodup)
    (unique : ∀u∈tags,∀v∈tags,f u=true → f v=true → u=v) : (tags.filter f).length≤1 := by
  by_cases ne : tags.filter f=[]
  · simp [ne]
  · obtain ⟨t,ht⟩:=List.exists_mem_of_ne_nil _ ne
    have inc : tags.filter f ⊆ [t] := by
      intro u hu
      have a:=List.mem_filter.mp hu
      have b:=List.mem_filter.mp ht
      exact List.mem_singleton.mpr (unique u a.1 t b.1 a.2 b.2)
    have size:=List.Nodup.length_le_of_subset (distinct.filter _) inc
    simpa using size

theorem total {α : Type} (allows : α → Nat → Bool) (cs : List α)
    (tags : List Nat) (distinct : tags.Nodup)
    (unique : ∀c∈cs,∀u∈tags,∀v∈tags,allows c u=true → allows c v=true → u=v) :
    (tags.map (load allows cs)).sum≤cs.length := by
  induction cs with
  | nil =>
    induction tags with
    | nil => exact Nat.le_refl _
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,load,Nat.zero_add,List.length_nil]
      exact ih (List.nodup_cons.mp distinct).2 (by simp)
  | cons c cs ih =>
    have bound:=one (allows c) tags distinct (unique c (by simp))
    have rest:=ih (fun v hv=>unique v (List.mem_cons_of_mem c hv))
    rw [split_load]
    simp only [List.length_cons]
    omega

private theorem low (k : Nat) (f : Nat → Nat) (ts : List Nat) (h : ∀t∈ts,k≤f t) :
    k*ts.length≤(ts.map f).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have ht:=h t (by simp)
    have more:=ih (fun u hu=>h u (List.mem_cons_of_mem t hu))
    simp only [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    omega

/-- At least one unused tag has at most the average number of allowed
old-only contexts. Distinct tags are needed; contexts may repeat. -/
theorem cheap {α : Type} (allows : α → Nat → Bool) (cs : List α)
    (tags : List Nat) (ne : tags≠[]) (distinct : tags.Nodup)
    (unique : ∀c∈cs,∀u∈tags,∀v∈tags,allows c u=true → allows c v=true → u=v) :
    ∃t∈tags,load allows cs t≤cs.length/tags.length := by
  apply Classical.byContradiction
  intro nope
  have pos:=List.length_pos_iff.mpr ne
  have more : cs.length<(cs.length/tags.length+1)*tags.length :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have each (t : Nat) (ht : t∈tags) : cs.length/tags.length+1≤load allows cs t := by
    have not_ : ¬load allows cs t≤cs.length/tags.length := fun h=>nope ⟨t,ht,h⟩
    omega
  have big:=low _ _ _ each
  have small:=total allows cs tags distinct unique
  omega

/-- On residues modulo 6h+1 the possible tail arities 1, 2 and 3 are
all injective. The proof checks only the possible Euclidean quotients. -/
theorem unit_tag (h k a b : Nat) (kr : 1≤k ∧ k≤3)
    (ar : a<6*h+1) (br : b<6*h+1) (same : (k*a)%(6*h+1)=(k*b)%(6*h+1)) : a=b := by
  let q:=6*h+1
  have positive : 0<q := by simp [q]
  have shape (u : Nat) (hu : u<q) : (k*u)/q<3 :=
    (Nat.div_lt_iff_lt_mul positive).mpr (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right u kr.2)
      (by omega))
  have liftA:=Nat.mod_add_div (k*a) q
  have liftB:=Nat.mod_add_div (k*b) q
  change (k*a)%q=(k*b)%q at same
  have cases3 (x : Nat) (small : x<3) : x=0 ∨ x=1 ∨ x=2 := by omega
  have ca:=cases3 _ (shape a ar)
  have cb:=cases3 _ (shape b br)
  have ck : k=1 ∨ k=2 ∨ k=3 := by omega
  rcases ca with u|u|u <;> rcases cb with v|v|v <;> rw [u] at liftA <;> rw [v] at liftB
  all_goals rcases ck with rfl|rfl|rfl <;> simp only [q,Nat.mul_zero,Nat.mul_one,Nat.one_mul,
    Nat.mul_two] at liftA liftB same <;> omega

end Erdos41.PrefixResidueAveraging
#print axioms Erdos41.PrefixResidueAveraging.cheap
#print axioms Erdos41.PrefixResidueAveraging.unit_tag
