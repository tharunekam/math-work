import W253Candidate

namespace Erickson.ExplicitCutoff
open OMA.EricksonBoundary

private def Choice (c m : Nat) : Prop := TriangleGoal c m ∨ (c,m) ∈ finiteExceptions

private theorem preserveException {p s k u code : Nat}
    (u3 : u < 3) (miss : ¬p ∣ s*k) (large : 10 < 2*(s*k)+u)
    (three : 3 ≤ s*k+u) (row : finiteRow p s (3*k+u) code = true) :
    Choice (2*(s*k)+u) (s*k+u) := by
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
  · exact Or.inr h

private theorem finiteChoice {g p c m u : Nat}
    (least : LeastMissing g p) (p29 : p < 29) (below : g < smallCut p)
    (u3 : u < 3) (hc : c = 2*g+u) (hm : m = g+u)
    (large : 10 < c) (three : 3 ≤ m) : Choice c m := by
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
    have cap : g < 108 := below
    change k < 108 at cap
    exact preserveException u3 miss large three (small_prime_3 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride5 (by decide)
    have cap : 3*k < 700 := below
    exact preserveException u3 miss large three (small_prime_5 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride7 (by decide)
    have cap : 15*k < 2548 := below
    exact preserveException u3 miss large three (small_prime_7 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride11 (by decide)
    have cap : 105*k < 9196 := below
    exact preserveException u3 miss large three (small_prime_11 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride13 (by decide)
    have cap : 1155*k < 16900 := below
    exact preserveException u3 miss large three (small_prime_13 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride17 (by decide)
    have cap : 15015*k < 35836 := below
    exact preserveException u3 miss large three (small_prime_17 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride19 (by decide)
    have cap : 255255*k < 218044 := below
    exact preserveException u3 miss large three (small_prime_19 ⟨3*k+u,by omega⟩)
  · obtain ⟨k,rfl⟩ := stride23 (by decide)
    have cap : 4849845*k < 2223916 := below
    exact preserveException u3 miss large three (small_prime_23 ⟨3*k+u,by omega⟩)

private theorem smallConfig {g p : Nat} (least : LeastMissing g p)
    (small : p < 29) : ∃ (N : Nat) (_ : SieveParameters p N),
      (p=3 ∧ N=2) ∨ (p=5 ∧ N=6) ∨ (p=7 ∧ N=12) ∨ (p=11 ∧ N=18) ∨ (p=13 ∧ N=24) ∨ (p=17 ∧ N=30) ∨ (p=19 ∧ N=150) ∨ (p=23 ∧ N=1050) := by
  rcases small_missing least small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨2,configuration3,by decide⟩
  · exact ⟨6,configuration5,by decide⟩
  · exact ⟨12,configuration7,by decide⟩
  · exact ⟨18,configuration11,by decide⟩
  · exact ⟨24,configuration13,by decide⟩
  · exact ⟨30,configuration17,by decide⟩
  · exact ⟨150,configuration19,by decide⟩
  · exact ⟨1050,configuration23,by decide⟩

private theorem exception_cap {c m : Nat} (member : (c,m) ∈ finiteExceptions) : c ≤ 841 := by
  have rows : finiteExceptions.all (fun pair => decide (pair.1 ≤ 841)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp rows (c,m) member)

theorem allTriangles {c m : Nat} (fromCutoff : 842 ≤ c) (three : 3 ≤ m) (below : m < c)
    (lower : c ≤ 2*m) (upper : 2*m ≤ c+2) : TriangleGoal c m := by
  let g := c-m
  have positive : 0 < g := by dsimp [g]; omega
  have palette : c=m+g := by dsimp [g]; omega
  have twice : 2*g ≤ c := by dsimp [g]; omega
  have target : g ≤ m := by dsimp [g]; omega
  obtain ⟨p,least⟩ := exists_least_missing g positive
  by_cases large : 29 ≤ p
  · obtain ⟨N,cfg,threshold⟩ := large_configuration positive least large
    exact triangle_of_sieve least cfg threshold palette twice lower target
  obtain ⟨N,cfg,cases⟩ := smallConfig least (by omega)
  by_cases threshold : 4*p^2*(N+1) ≤ g
  · exact triangle_of_sieve least cfg threshold palette twice lower target
  have hp : p < 29 ∧ 4*p^2*(N+1) = smallCut p := by
    rcases cases with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have cutoff : g < smallCut p := by omega
  let u := 2*m-c
  have hu : u < 3 := by dsimp [u]; omega
  have ec : c=2*g+u := by dsimp [u]; omega
  have em : m=g+u := by dsimp [u]; omega
  rcases finiteChoice least hp.1 cutoff hu ec em (by omega) three with ok|exception
  · exact ok
  · have cap := exception_cap exception
    omega

#print axioms allTriangles
end Erickson.ExplicitCutoff
