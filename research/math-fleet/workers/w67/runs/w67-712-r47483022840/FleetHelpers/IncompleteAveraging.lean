import FleetHelpers.IncompletePattern

namespace FleetHelpers.IncompleteAveraging

open Finset FleetHelpers.IncompletePattern

variable {I : Type*} [Fintype I] [DecidableEq I]

private def E (x f : I → ℝ) : ℝ := ∑ i, x i*f i

private def T (x : I → ℝ) (f : I → I → I → ℝ) : ℝ :=
  E x (fun i => E x (fun j => E x (fun k => f i j k)))

def out (p : I → I → I → Bool) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, x j*(bit (p i i j) : ℝ)

def missing (p : I → I → I → Bool) (x : I → ℝ) (i : I) : ℝ :=
  ∑ j, x j*(hole p i j : ℝ)

def score (p : I → I → I → Bool) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (x i*x j*x k)*(bit (p i j k) : ℝ)

omit [DecidableEq I] in
private theorem E_add (x f g : I → ℝ) :
    E x (fun i => f i+g i) = E x f+E x g := by simp [E,mul_add,sum_add_distrib]

omit [DecidableEq I] in
private theorem E_mono {x f g : I → ℝ} (nn : ∀ i, 0 ≤ x i) (le : ∀ i, f i ≤ g i) :
    E x f ≤ E x g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (nn i)

omit [DecidableEq I] in
private theorem E_left (x f : I → ℝ) (a : ℝ) :
    E x (fun i => a*f i) = a*E x f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
private theorem E_right (x f : I → ℝ) (a : ℝ) :
    E x (fun i => f i*a) = E x f*a := by
  unfold E
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
private theorem E_one (x : I → ℝ) (mass : ∑ i, x i = 1) :
    E x (fun _ => 1) = 1 := by simpa [E] using mass

private theorem E_diag (x f : I → ℝ) (i : I) :
    E x (fun j => (diag i j : ℝ)*f j) = x i*f i := by
  classical
  unfold E
  calc
    _ = ∑ j : I, if j=i then x i*f i else 0 := by
      apply sum_congr rfl
      intro j _
      by_cases eq : j=i
      · subst j
        simp [IncompletePattern.diag]
      · simp [IncompletePattern.diag,eq,Ne.symm eq]
    _ = _ := by simp

private theorem E_diag_one (x : I → ℝ) (i : I) :
    E x (fun j => (diag i j : ℝ)) = x i := by
  simpa only [mul_one] using E_diag x (fun _ => 1) i

omit [DecidableEq I] in
private theorem E_swap (x : I → ℝ) (f : I → I → ℝ) :
    E x (fun i => E x (fun j => f i j)) = E x (fun j => E x (fun i => f i j)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
private theorem T_mono {x : I → ℝ} {f g : I → I → I → ℝ}
    (nn : ∀ i, 0 ≤ x i) (le : ∀ i j k, f i j k ≤ g i j k) : T x f ≤ T x g :=
  E_mono nn fun i => E_mono nn fun j => E_mono nn fun k => le i j k

omit [DecidableEq I] in
private theorem T_one (x : I → ℝ) (mass : ∑ i, x i = 1) : T x (fun _ _ _ => 1) = 1 := by
  simp only [T,E_one x mass]

omit [DecidableEq I] in
private theorem T_add (x : I → ℝ) (f g : I → I → I → ℝ) :
    T x (fun i j k => f i j k+g i j k) = T x f+T x g := by
  simp only [T,E_add]

omit [DecidableEq I] in
private theorem cycle (x : I → ℝ) (f : I → I → I → ℝ) :
    T x (fun i j k => f j k i) = T x f := by
  unfold T
  calc
    _ = E x (fun j => E x (fun i => E x (fun k => f j k i))) := E_swap x _
    _ = _ := congrArg (E x) (funext fun j => E_swap x fun i k => f j k i)

omit [DecidableEq I] in
private theorem score_eq (p : I → I → I → Bool) (x : I → ℝ) :
    T x (fun i j k => (bit (p i j k) : ℝ)) = score p x := by
  simp only [T,E,score,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun k _ => by ring

private theorem triple_diag (x : I → ℝ) :
    T x (fun i j k => (diag i j : ℝ)*(diag j k : ℝ)) = ∑ i, x i^3 := by
  simp only [T,E_left,E_diag_one,E_diag]
  unfold E
  exact sum_congr rfl fun i _ => by ring

omit [DecidableEq I] in
private theorem center {f : I → I → ℝ} (x : I → ℝ) :
    T x (fun i j k => f i j*f i k) = ∑ i, x i*(E x (f i))^2 := by
  simp only [T,E_left,E_right]
  unfold E
  exact sum_congr rfl fun i _ => by ring

private theorem double (f : I → I → ℝ) (x : I → ℝ) :
    T x (fun i j k => (diag i j : ℝ)*f i k) = ∑ i, x i^2*E x (f i) := by
  simp only [T,E_left,E_right,E_diag_one]
  unfold E
  exact sum_congr rfl fun i _ => by ring

theorem balance {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (x : I → ℝ) (mass : ∑ i, x i=1) :
    2*(∑ i, x i*out p x i)=1-(∑ i,x i^2)-(∑ i,x i*missing p x i) := by
  have point (i j : I) :
      (bit (p i i j) : ℝ)+(bit (p j j i) : ℝ)+(hole p i j : ℝ)+(diag i j : ℝ) = 1 := by
    exact_mod_cast partition h s12 s23 i j
  have ag := congrArg (fun f : I → I → ℝ => E x (fun i => E x (f i))) (funext fun i => funext (point i))
  simp only [E_add,E_one x mass,E_diag_one] at ag
  have swap := E_swap x (fun i j => (bit (p i i j) : ℝ))
  rw [← swap] at ag
  change (∑ i, x i*out p x i)+(∑ i, x i*out p x i)+(∑ i, x i*missing p x i)+(∑ i, x i*x i) = 1 at ag
  simpa only [pow_two] using (show 2*(∑ i,x i*out p x i)=1-(∑ i,x i*x i)-(∑ i,x i*missing p x i) by
    linarith only [ag])

theorem score_bound {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i=1) :
    score p x ≤ 1-(∑ i,x i^3)-3*(∑ i,x i*out p x i^2)-3*(∑ i,x i^2*missing p x i) := by
  let f (i j k : I) : ℝ := (bit (p i i j) : ℝ)*(bit (p i i k) : ℝ)
  let g (i j k : I) : ℝ := (diag i j : ℝ)*(hole p i k : ℝ)
  have bound (i j k : I) :
      (bit (p i j k) : ℝ)+(diag i j : ℝ)*(diag j k : ℝ)+
        f i j k+f j k i+f k i j+g i j k+g j k i+g k i j ≤ 1 := by
    dsimp only [f,g]
    exact_mod_cast triple h s12 s23 i j k
  have ag := T_mono nn bound
  simp only [T_add,T_one x mass,score_eq,triple_diag] at ag
  have sym1 (t : I → I → I → ℝ) : T x (fun i j k => t j k i) = T x t := cycle x t
  have sym2 (t : I → I → I → ℝ) : T x (fun i j k => t k i j) = T x t :=
    (cycle x (fun i j k => t j k i)).trans (cycle x t)
  rw [sym1 f,sym2 f,sym1 g,sym2 g] at ag
  have fv : T x f = ∑ i,x i*out p x i^2 := center (f := fun i j => (bit (p i i j) : ℝ)) x
  have gv : T x g = ∑ i,x i^2*missing p x i := double (fun i j => (hole p i j : ℝ)) x
  rw [fv,gv] at ag
  linarith only [ag]

/-- Every symmetric tetrahedron-free finite pattern satisfying the local
missing-mass bound has score at most five ninths at these weights. -/
theorem upper {p : I → I → I → Bool} (h : FourFree p)
    (s12 : ∀ i j k, p i j k = p j i k) (s23 : ∀ i j k, p i j k = p i k j)
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (mass : ∑ i, x i=1)
    (small : ∀ i, 0 < x i → x i ≤ 1/3)
    (holes : ∀ i, 0 < x i → x i+3*missing p x i ≤ 2/3) : score p x ≤ 5/9 :=
  IncompleteTournament.upper x (out p x) (missing p x) (score p x)
    nn mass (balance h s12 s23 x mass) (score_bound h s12 s23 x nn mass) small holes

#print axioms balance
#print axioms score_bound
#print axioms upper
end FleetHelpers.IncompleteAveraging
