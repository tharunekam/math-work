import Elementary

namespace MO121687.Full
open MvPolynomial

theorem elem_over {A : Type*} [CommSemiring A] (xs : List A) (k : ℕ) (h : xs.length < k) :
    elem xs k = 0 := by
  induction xs generalizing k with
  | nil => cases k with | zero => simp at h | succ _ => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      simp only [List.length_cons] at h
      rw [elem,ih _ (by omega),ih _ (by omega),mul_zero,add_zero]

theorem recover_elem {σ : Type*} (xs : List (Poly σ)) (k : ℕ) :
    (xs.length.choose k : Poly σ)*elemMean xs k = elem xs k := by
  by_cases hk : k ≤ xs.length
  · have hn : (xs.length.choose k:ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
    rw [elemMean,←mul_assoc,←MvPolynomial.C_eq_coe_nat,←map_mul]
    simp [hn]
  · simp [elemMean,elem_over xs k (by omega)]

/-- Removing any number of exterior selections replaces them by powers of
the predecessor. The proof uses the one-deletion bound successively. -/
theorem elemMean_deletions {σ : Type*} (a : Poly σ) (xs : List (Poly σ))
    (ha : Positive a) (hp : ∀ x ∈ xs, Positive x) (hb : ∀ x ∈ xs, Below x a)
    {l k : ℕ} (hlk : l ≤ k) (hk : k ≤ xs.length) :
    Below (elemMean xs k) (a^(k-l)*elemMean xs l) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction j with
  | zero => simp [Below]
  | succ j ih =>
    have hs := elemMean_delete a xs hp hb (k:=l+j) (by omega)
    have hi := (ih (by omega) (by omega)).mul_right ha
    intro m
    apply (hs m).trans
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,pow_succ,mul_comm,mul_assoc,mul_left_comm] using hi m

theorem below_product {σ : Type*} {x y u v : Poly σ} (h : Below x y) (g : Below u v)
    (hu : Positive u) (hy : Positive y) : Below (x*u) (y*v) := by
  intro m
  apply (h.mul_right hu m).trans
  simpa [mul_comm] using g.mul_right hy m

noncomputable def exterior {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ) : Poly σ :=
  pre.prod^q * elemMean (pre.map (·^2)) (s-i.1) * elemMean pre (b-i.2)

def layerSupport (k g s : ℕ) : Finset ℕ :=
  (Finset.range (s+1)).filter (fun u => u ≤ g ∧ s-u ≤ k)

def grid (k g s b : ℕ) : Finset (ℕ×ℕ) := layerSupport k g s ×ˢ layerSupport k g b

theorem mem_grid {k g s b : ℕ} {i : ℕ×ℕ} :
    i ∈ grid k g s b ↔
      ((i.1 ≤ s ∧ i.1 ≤ g ∧ s-i.1 ≤ k) ∧ (i.2 ≤ b ∧ i.2 ≤ g ∧ b-i.2 ≤ k)) := by
  simp only [grid,layerSupport,Finset.mem_product,Finset.mem_filter,Finset.mem_range_succ_iff]

theorem list_prod_positive {σ : Type*} (xs : List (Poly σ)) (hp : ∀ x∈xs, Positive x) :
    Positive xs.prod := by
  induction xs with
  | nil => exact Positive.one
  | cons x xs ih =>
    rw [List.prod_cons]
    exact (hp x (by simp)).mul (ih (fun y hy => hp y (by simp [hy])))

theorem exterior_positive {σ : Type*} (pre : List (Poly σ)) (q s b : ℕ) (i : ℕ×ℕ)
    (hp : ∀ x∈pre, Positive x) : Positive (exterior pre q s b i) := by
  have hs : ∀ y∈pre.map (·^2), Positive y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (hp _ hx).pow 2
  exact (((list_prod_positive pre hp).pow q).mul (elemMean_positive _ hs _)).mul
    (elemMean_positive _ hp _)

noncomputable def exteriorTest {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) : Poly σ :=
  if d ≤ q*g+2*i.1+i.2 then exterior pre q s b i*a^(q*g+2*i.1+i.2-d) else 0

theorem exteriorTest_positive {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (i : ℕ×ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a) :
    Positive (exteriorTest pre a q g s b d i) := by
  unfold exteriorTest
  split
  · exact (exterior_positive _ _ _ _ _ hp).mul (ha.pow _)
  · exact Positive.zero

theorem exteriorTest_mono {σ : Type*} (pre : List (Poly σ)) (a : Poly σ)
    (q g s b d : ℕ) (hp : ∀ x∈pre, Positive x) (ha : Positive a)
    (hb : ∀ x∈pre, Below x a) (m : σ →₀ ℕ) :
    MonotoneOn (fun i => (exteriorTest pre a q g s b d i).coeff m)
      (grid pre.length g s b : Set (ℕ×ℕ)) := by
  intro i hi j hj hij
  obtain ⟨⟨hi₁,_,hi₃⟩,⟨hi₄,_,hi₆⟩⟩ := mem_grid.mp hi
  obtain ⟨⟨hj₁,_,_⟩,⟨hj₄,_,_⟩⟩ := mem_grid.mp hj
  have hu := hij.1
  have hv := hij.2
  by_cases hd : d ≤ q*g+2*i.1+i.2
  · have hdj : d ≤ q*g+2*j.1+j.2 := by omega
    simp only [exteriorTest,if_pos hd,if_pos hdj]
    have hp₂ : ∀ y∈pre.map (·^2), Positive y := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy; exact (hp _ hx).pow 2
    have hb₂ : ∀ y∈pre.map (·^2), Below y (a^2) := by
      intro y hy; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      simpa only [pow_two] using below_product (hb _ hx) (hb _ hx) (hp _ hx) ha
    have h₁ := elemMean_deletions (a^2) (pre.map (·^2)) (ha.pow 2) hp₂ hb₂
      (l:=s-j.1) (k:=s-i.1) (by omega) (by simpa only [List.length_map] using hi₃)
    have h₂ := elemMean_deletions a pre ha hp hb (l:=b-j.2) (k:=b-i.2) (by omega) hi₆
    have hh := below_product h₁ h₂ (elemMean_positive _ hp _)
      (((ha.pow 2).pow _).mul (elemMean_positive _ hp₂ _))
    have H := (hh.mul_right ((list_prod_positive pre hp).pow q)).mul_right (ha.pow (q*g+2*i.1+i.2-d))
    have he : q*g+2*j.1+j.2-d = 2*((s-i.1)-(s-j.1))+((b-i.2)-(b-j.2))+(q*g+2*i.1+i.2-d) := by omega
    rw [he,pow_add,pow_add,pow_mul]
    simpa only [exterior,mul_comm,mul_assoc,mul_left_comm] using H m
  · simpa [exteriorTest,hd] using exteriorTest_positive pre a q g s b d j hp ha m

#print axioms exteriorTest_mono
end MO121687.Full
