module
prelude
public import Init
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.ResolutionPacking

private def mass : Nat → List Nat → Nat
  | 0, _ => 0
  | M+1, xs => xs.count M + mass M xs

private theorem mass_cons (M a : Nat) (xs : List Nat) :
    mass M (a::xs) = mass M xs + (if a<M then 1 else 0) := by
  induction M with
  | zero => simp [mass]
  | succ M ih =>
    simp only [mass,List.count_cons,ih]
    by_cases h : a=M
    · subst a; simp <;> omega
    · have bo : (a==M)=false := by simpa using h
      by_cases lt : a<M
      · have lt' : a<M+1 := by omega
        simp [bo,lt,lt'] <;> omega
      · have ge : ¬ a<M+1 := by omega
        simp [bo,lt,ge]

private theorem mass_eq (M : Nat) (xs : List Nat) (cover : ∀ a∈xs, a<M) :
    mass M xs=xs.length := by
  induction xs with
  | nil => induction M with
           | zero => rfl
           | succ M ih =>
             have empty := ih (by intro a ha; simp at ha)
             simpa only [mass,List.count_nil,Nat.zero_add] using empty
  | cons a xs ih =>
    have ha := cover a (by simp)
    have rest : ∀ x∈xs, x<M := by intro x hx; exact cover x (by simp [hx])
    simp [mass_cons,ha,ih rest]

private theorem mass_le (M B : Nat) (xs : List Nat) (cap : ∀ a, a<M → xs.count a≤B) :
    mass M xs ≤ M*B := by
  induction M with
  | zero => simp [mass]
  | succ M ih =>
    have hm : xs.count M≤B := cap M (by omega)
    have prev : mass M xs≤M*B := ih (fun a ha => cap a (by omega))
    simp only [mass,Nat.succ_mul]
    omega

/-- A list of shell hits, each tagged by the exponent of its actual physical
width. A bound per physical width applies even when the centers change. -/
theorem hits (tags : List Nat) (M B : Nat)
    (cover : ∀ h∈tags, h<M) (cap : ∀ h, h<M → tags.count h≤B) :
    tags.length≤M*B := by
  rw [←mass_eq M tags cover]
  exact mass_le M B tags cap

private theorem lower (rows : List (List Nat)) (r : Nat)
    (many : ∀ s∈rows, r≤s.length) : rows.length*r ≤ rows.flatten.length := by
  induction rows with
  | nil => simp
  | cons a rows ih =>
    have ha := many a (by simp)
    have rest : ∀ s∈rows, r≤s.length := by intro s hs; exact many s (by simp [hs])
    have h := ih rest
    simp only [List.length_cons,Nat.succ_mul,List.flatten_cons,List.length_append]
    omega

/-- If each qualifying shell contributes r distinct resolution occurrences
and each physical width receives B charges, the number of such shells times r
is bounded by the number M of possible physical exponents times B. -/
theorem qualifying_shells (rows : List (List Nat)) (M B r : Nat)
    (many : ∀ s∈rows, r≤s.length) (cover : ∀ h∈rows.flatten, h<M)
    (cap : ∀ h, h<M → rows.flatten.count h≤B) :
    rows.length*r≤M*B := Nat.le_trans (lower rows r many) (hits rows.flatten M B cover cap)

theorem physical_exponent_bound (k j k₀ K J : Nat) (span : k₀≤k ∧ k<k₀+K)
    (resolution : 1≤j ∧ j≤J) (integer_width : J≤k₀) :
    k-j-(k₀-J)<K+J-1 := by omega

end Erdos41.ResolutionPacking
#print axioms Erdos41.ResolutionPacking.qualifying_shells
#print axioms Erdos41.ResolutionPacking.physical_exponent_bound
