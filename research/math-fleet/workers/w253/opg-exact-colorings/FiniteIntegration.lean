import TriangleRealization
import ResidualCoverage
import MarkedParent
import HomogeneousTable

namespace OMA.EricksonBoundary

/-- The small-case computation returns an actual triangle, an excluded marked
rectangle, or a member of the nineteen explicitly realized homogeneous cases. -/
def FiniteOutcome (c m : Nat) : Prop :=
  TriangleGoal c m ∨ ¬ ParentConstraint c m ∨
    ∃ j : Fin 19, let w := homogeneousCases[j.val]!
      (w.c,w.m) = (c,m)

private theorem finite_exception_outcome {c m : Nat}
    (hm : (c,m) ∈ finiteExceptions) : FiniteOutcome c m := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
  have len : finiteExceptions.length = 70 := by decide
  have he : finiteExceptions[j]! = (c,m) := by
    rw [getElem!_pos finiteExceptions j hj]
    exact eq
  rcases residual_coverage ⟨j,by omega⟩ with marked | other
  · obtain ⟨i,hi⟩ := marked
    have ident := hi.trans he
    have hc : (markedCases[i.val]!).c = c := congrArg Prod.fst ident
    have hcm : (markedCases[i.val]!).m = m := congrArg Prod.snd ident
    apply Or.inr ∘ Or.inl
    rw [← hc, ← hcm]
    exact marked_parent_impossible _ (marked_cases_checked i)
  · obtain ⟨i,hi⟩ := other
    exact Or.inr (Or.inr ⟨i,hi.trans he⟩)

private theorem row_outcome {p s k u code : Nat}
    (u3 : u < 3) (miss : ¬p ∣ s*k) (large : 10 < 2*(s*k)+u)
    (three : 3 ≤ s*k+u) (row : finiteRow p s (3*k+u) code = true) :
    FiniteOutcome (2*(s*k)+u) (s*k+u) := by
  have div3 : (3*k+u)/3 = k := by omega
  have mod3 : (3*k+u)%3 = u := by omega
  have nmod : ¬s*k%p = 0 := fun h => miss (Nat.dvd_of_mod_eq_zero h)
  simp only [finiteRow,div3,mod3,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.contains_iff_mem] at row
  rcases row with ((((h|h)|h)|h)|h)
  · exact (nmod h).elim
  · omega
  · omega
  · exact Or.inl (finite_gives_triangle h.2)
  · exact finite_exception_outcome h

/-- The first gap outside the finite table for the least missing odd prime. -/
def smallCut : Nat → Nat
  | 3 => 180
  | 5 => 1300
  | 7 => 6468
  | 11 => 39204
  | 13 => 130468
  | 17 => 519044
  | 19 => 1480100
  | 23 => 4877380
  | _ => 0

theorem small_table_outcome {g p c m u : Nat}
    (least : LeastMissing g p) (p29 : p < 29) (below : g < smallCut p)
    (u3 : u < 3) (hc : c = 2*g+u) (hm : m = g+u)
    (large : 10 < c) (three : 3 ≤ m) : FiniteOutcome c m := by
  subst c
  subst m
  have miss := least.2.2.1
  have prior := least.2.2.2
  have stride5 (hp : 3 < p) : 3 ∣ g := by
    have curr := prior 3 hp (by decide) (by decide)
    exact curr
  have stride7 (hp : 5 < p) : 15 ∣ g := by
    have curr := prior 5 hp (by decide) (by decide)
    exact (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd (stride5 (by omega)) curr
  have stride11 (hp : 7 < p) : 105 ∣ g := by
    have curr := prior 7 hp (by decide) (by decide)
    exact (show Nat.Coprime 15 7 by decide).mul_dvd_of_dvd_of_dvd (stride7 (by omega)) curr
  have stride13 (hp : 11 < p) : 1155 ∣ g := by
    have curr := prior 11 hp (by decide) (by decide)
    exact (show Nat.Coprime 105 11 by decide).mul_dvd_of_dvd_of_dvd (stride11 (by omega)) curr
  have stride17 (hp : 13 < p) : 15015 ∣ g := by
    have curr := prior 13 hp (by decide) (by decide)
    exact (show Nat.Coprime 1155 13 by decide).mul_dvd_of_dvd_of_dvd (stride13 (by omega)) curr
  have stride19 (hp : 17 < p) : 255255 ∣ g := by
    have curr := prior 17 hp (by decide) (by decide)
    exact (show Nat.Coprime 15015 17 by decide).mul_dvd_of_dvd_of_dvd (stride17 (by omega)) curr
  have stride23 (hp : 19 < p) : 4849845 ∣ g := by
    have curr := prior 19 hp (by decide) (by decide)
    exact (show Nat.Coprime 255255 19 by decide).mul_dvd_of_dvd_of_dvd (stride19 (by omega)) curr
  rcases small_missing least p29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · let k := g
    have eq : g = 1*k := (Nat.one_mul _).symm
    rw [eq] at miss large three ⊢
    have cap : g < 180 := below
    change k < 180 at cap
    exact row_outcome u3 miss large three (small_prime_3 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride5 (by decide)
    have cap : 3*k < 1300 := below
    exact row_outcome u3 miss large three (small_prime_5 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride7 (by decide)
    have cap : 15*k < 6468 := below
    exact row_outcome u3 miss large three (small_prime_7 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride11 (by decide)
    have cap : 105*k < 39204 := below
    exact row_outcome u3 miss large three (small_prime_11 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride13 (by decide)
    have cap : 1155*k < 130468 := below
    exact row_outcome u3 miss large three (small_prime_13 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride17 (by decide)
    have cap : 15015*k < 519044 := below
    exact row_outcome u3 miss large three (small_prime_17 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride19 (by decide)
    have cap : 255255*k < 1480100 := below
    exact row_outcome u3 miss large three (small_prime_19 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride23 (by decide)
    have cap : 4849845*k < 4877380 := below
    exact row_outcome u3 miss large three (small_prime_23 ⟨3*k+u,by omega⟩)

theorem finite_boundary {g p N c m : Nat} (least : LeastMissing g p)
    (cases : (p=3 ∧ N=4) ∨ (p=5 ∧ N=12) ∨ (p=7 ∧ N=32) ∨
      (p=11 ∧ N=80) ∨ (p=13 ∧ N=192) ∨ (p=17 ∧ N=448) ∨
      (p=19 ∧ N=1024) ∨ (p=23 ∧ N=2304))
    (small : g < 4*p^2*(N+1)) (hc : 10 < c) (hm : 3 ≤ m) (cg : c=m+g)
    (lower : c ≤ 2*m) (upper : 2*m ≤ c+2) (parent : ParentConstraint c m) :
    TriangleGoal c m ∨ ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  have hp : p < 29 ∧ 4*p^2*(N+1) = smallCut p := by
    rcases cases with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  rw [hp.2] at small
  let u := 2*m-c
  have hu : u < 3 := by dsimp [u]; omega
  have ec : c=2*g+u := by dsimp [u]; omega
  have em : m=g+u := by dsimp [u]; omega
  rcases small_table_outcome least hp.1 small hu ec em hc hm with t|impossible|exceptional
  · exact Or.inl t
  · exact (impossible parent).elim
  · obtain ⟨i,h⟩ := exceptional
    have h1 : (homogeneousCases[i.val]!).c = c := congrArg Prod.fst h
    have h2 : (homogeneousCases[i.val]!).m = m := congrArg Prod.snd h
    apply Or.inr
    rw [← h1, ← h2]
    exact Erickson.Homogeneous.table_avoids i

end OMA.EricksonBoundary
