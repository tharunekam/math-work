/-! Integer consequences of decomposing a six-vertex-critical graph as a
complete join of indecomposable critical factors. Gallai's inequality on each
nonsingleton factor gives its order at least twice its chromatic number less
one. A nonsingleton indecomposable factor has chromatic number at least three. -/
namespace E19CriticalProfile

abbrev Factor := Nat × Nat
def admissible (a : Factor) := 3 ≤ a.1 ∧ 2*a.1 ≤ a.2+1

private theorem totals (parts : List Factor) (h : ∀ a ∈ parts, admissible a) :
    3*parts.length ≤ (parts.map Prod.fst).sum ∧
    2*(parts.map Prod.fst).sum ≤ (parts.map Prod.snd).sum + parts.length := by
  induction parts with
  | nil => decide
  | cons a tail ih =>
    obtain ⟨low,big⟩ := h a List.mem_cons_self
    obtain ⟨count,order⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

/-- If a six-critical graph has at most ten vertices, every possibility for the
number of singleton (universal-vertex) join factors follows from this bound.
The only option without any singleton beyond order six has exactly two
five-vertex, three-chromatic factors. -/
theorem profile (single n : Nat) (parts : List Factor)
    (atoms : ∀ a ∈ parts, admissible a)
    (chromatic : single + (parts.map Prod.fst).sum = 6)
    (order : single + (parts.map Prod.snd).sum = n) (small : n ≤ 10) :
    (n = 6 → single = 6) ∧ n ≠ 7 ∧ (n = 8 → 3 ≤ single) ∧
      (n = 9 → 2 ≤ single) ∧
      (n = 10 → 1 ≤ single ∨ parts = [(3,5),(3,5)]) := by
  have bound := totals parts atoms
  cases parts with
  | nil =>
    simp only [List.map_nil,List.sum_nil,Nat.add_zero] at chromatic order
    omega
  | cons a tail =>
    have aa := atoms a List.mem_cons_self
    cases tail with
    | nil =>
      simp [admissible] at aa
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at chromatic order
      exact ⟨by omega,by omega,by omega,by omega,fun _ => Or.inl (by omega)⟩
    | cons b rest =>
      have bb := atoms b (List.mem_cons_of_mem _ List.mem_cons_self)
      have noMore : rest = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at bound
        omega
      subst rest
      obtain ⟨ak,an⟩ := aa
      obtain ⟨bk,bn⟩ := bb
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at chromatic order
      have aeq : a = (3,5) := Prod.ext (by omega) (by omega)
      have beq : b = (3,5) := Prod.ext (by omega) (by omega)
      refine ⟨by omega,by omega,by omega,by omega,fun _ => Or.inr ?_⟩
      rw [aeq,beq]

end E19CriticalProfile
#print axioms E19CriticalProfile.profile
