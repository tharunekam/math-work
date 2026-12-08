prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Count
import Init.Data.List.Nat.Sum
import Init.Data.List.Erase
import Init.Data.List.Perm
import Init.Data.List.Nat.Range
import Init.Omega

/-! Finite counting inequalities for the number of distinct square-sum
values from the number of ordered collisions. All quantities are natural
numbers and the domain can be any finite list. -/
namespace SunDyadicEnergy

private theorem double_product (a b : Nat) : a*b+b*a ≤ a*a+b*b := by
  have ordered (u d : Nat) : u*(u+d)+(u+d)*u ≤ u*u+(u+d)*(u+d) := by
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  rcases Nat.le_total a b with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ordered a d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [Nat.add_comm] using ordered b d

def squares (counts : List Nat) : Nat := (counts.map (fun c => c*c)).sum

private theorem cross (a : Nat) (l : List Nat) :
    a*l.sum+l.sum*a ≤ l.length*(a*a)+squares l := by
  induction l with
  | nil => simp [squares]
  | cons b l ih =>
    have term := double_product a b
    simp only [List.sum_cons, List.length_cons, Nat.mul_add, Nat.add_mul, Nat.succ_mul,
      squares,List.map_cons] at *
    omega

/-- The finite Cauchy–Schwarz inequality for a list of multiplicities. -/
theorem cauchy (l : List Nat) : l.sum*l.sum ≤ l.length*squares l := by
  induction l with
  | nil => simp [squares]
  | cons a l ih =>
    have cr := cross a l
    simp only [squares,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_mul,
      Nat.mul_add] at *
    omega

private def total (l : List α) (f : α → Nat) := (l.map f).sum

private theorem total_add (l : List α) (f g : α → Nat) :
    total l (fun a => f a + g a) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private def freq (v : α → Nat) (ps : List α) (k : Nat) :=
  (ps.filter (fun p => v p == k)).length

private theorem one_key (ks : List Nat) (nd : ks.Nodup) (a : Nat) (w : Nat → Nat) :
    total ks (fun k => if a=k then w k else 0) = if a∈ks then w a else 0 := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have step := ih tail
    by_cases eq : a=k
    · subst a
      simpa [total,fresh] using congrArg (w k+·) step
    · simpa [total,eq] using step

private theorem weighted (v : α → Nat) (ps : List α) (ks : List Nat) (nd : ks.Nodup)
    (cover : ∀ p ∈ ps, v p ∈ ks) (w : Nat → Nat) :
    total ks (fun k => freq v ps k*w k) = total ps (fun p => w (v p)) := by
  induction ps with
  | nil =>
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [total,List.map_cons,List.sum_cons,freq,List.filter_nil,List.length_nil,
        Nat.zero_mul,Nat.zero_add,List.map_nil,List.sum_nil] at *
      exact ih (List.nodup_cons.mp nd).2 (by simp)
  | cons p ps ih =>
    have tail := ih (fun q hq => cover q (List.mem_cons_of_mem _ hq))
    have here := cover p (List.mem_cons_self ..)
    have point (k : Nat) : freq v (p::ps) k*w k =
        (if v p=k then w k else 0)+freq v ps k*w k := by
      by_cases h : v p=k
      · simp [freq,h,Nat.succ_mul]
        exact Nat.add_comm _ _
      · simp [freq,h]
    rw [show (fun k => freq v (p::ps) k*w k) = _ from funext point]
    rw [total_add,one_key ks nd,if_pos here,tail]
    rfl

private def collisions (ps : List α) (v : α → Nat) : List (α × α) :=
  ps.flatMap (fun p => (ps.filter (fun q => v q == v p)).map (Prod.mk p))

private theorem collision_length (ps : List α) (v : α → Nat) :
    (collisions ps v).length = total ps (fun p => freq v ps (v p)) := by
  simp only [collisions, List.length_flatMap,List.length_map,total,freq]

private theorem collision_nodup (ps : List α) (nd : ps.Nodup) (v : α → Nat) :
    (collisions ps v).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro p _
    apply List.pairwise_map.mpr
    have h := (List.filter_sublist (p:=fun q => v q == v p) (l:=ps)).nodup nd
    exact h.imp (fun ab same => ab (congrArg Prod.snd same))
  · apply nd.imp
    intro a b ab x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ab (congrArg Prod.fst eq)

private theorem collision_mem {ps : List α} {v : α → Nat} {p : α × α}
    (h : p ∈ collisions ps v) : p.1 ∈ ps ∧ p.2 ∈ ps ∧ v p.1 = v p.2 := by
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  obtain ⟨hj,eq⟩ := List.mem_filter.mp hj
  exact ⟨hi,hj,(beq_iff_eq.mp eq).symm⟩

/-- If the equal-value ordered pairs from a finite list have distinct codes
below B, then the number of image values times B bounds the square of the
number of domain points. Only the image list needs a prescribed ordering. -/
theorem image_bound (ps : List α) (v : α → Nat) (ks : List Nat) (B : Nat)
    (nd : ps.Nodup) (kd : ks.Nodup) (cover : ∀ p ∈ ps, v p ∈ ks)
    (code : α × α → Nat)
    (small : ∀ i ∈ ps, ∀ j ∈ ps, v i=v j → code (i,j)<B)
    (one : ∀ i ∈ ps, ∀ j ∈ ps, ∀ i' ∈ ps, ∀ j' ∈ ps,
      v i=v j → v i'=v j' → code (i,j)=code (i',j') → (i,j)=(i',j')) :
    ps.length^2 ≤ ks.length*B := by
  let counts := ks.map (freq v ps)
  have mass := weighted v ps ks kd cover (fun _ => 1)
  have simple (l : List α) : total l (fun _ => 1)=l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [total] at *; omega
  have m : counts.sum=ps.length := by simpa only [counts,total,Nat.mul_one] using mass.trans (simple ps)
  have e := weighted v ps ks kd cover (freq v ps)
  have e' : squares counts=(collisions ps v).length := by
    simpa only [counts,squares,total,List.map_map,Function.comp_def,collision_length] using e
  have packed : ((collisions ps v).map code).Nodup := by
    apply List.pairwise_map.mpr
    apply (collision_nodup ps nd v).imp_of_mem
    intro x y hx hy ne eq
    obtain ⟨i,j⟩ := x
    obtain ⟨i',j'⟩ := y
    obtain ⟨hi,hj,ev⟩ := collision_mem hx
    obtain ⟨hi',hj',ev'⟩ := collision_mem hy
    exact ne (one i hi j hj i' hi' j' hj' ev ev' eq)
  have size := packed.length_le_of_subset (l₂:=List.range B) (by
    intro n hn
    obtain ⟨⟨i,j⟩,hp,rfl⟩ := List.mem_map.mp hn
    obtain ⟨hi,hj,ev⟩ := collision_mem hp
    exact List.mem_range.mpr (small i hi j hj ev))
  simp only [List.length_map,List.length_range] at size
  have cs := cauchy counts
  rw [m,e',show counts.length=ks.length from List.length_map _] at cs
  exact Nat.le_trans (by simpa only [Nat.pow_two] using cs) (Nat.mul_le_mul_left _ size)

#print axioms cauchy
#print axioms image_bound
end SunDyadicEnergy
