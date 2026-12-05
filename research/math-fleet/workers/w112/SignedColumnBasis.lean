import Mathlib

/-! Integral bases chosen from the actual columns of a signed sparse matrix. -/
namespace W112.SignedColumnBasis

variable {R C : Type*} [DecidableEq C]

def eval (A : R → C → ℤ) (J : Finset C) (w : C → ℤ) (r : R) : ℤ :=
  ∑ c ∈ J, w c * A r c

/-- J spans the columns indexed by S, and admits no nontrivial integral relation. -/
def ColumnBasis (A : R → C → ℤ) (S J : Finset C) : Prop :=
  J ⊆ S ∧
  (∀ c ∈ S, ∃ w : C → ℤ, ∀ r, eval A J w r = A r c) ∧
  ∀ w : C → ℤ, (∀ r, eval A J w r = 0) → ∀ c ∈ J, w c = 0

/-- A unit pivot eliminates row i from every column. -/
def contract (A : R → C → ℤ) (i : R) (b : C) (r : R) (c : C) : ℤ :=
  A r c - A i b * A i c * A r b

theorem eval_contract (A : R → C → ℤ) (i : R) (b : C) (J : Finset C)
    (w : C → ℤ) (r : R) :
    eval (contract A i b) J w r = eval A J w r - A i b * eval A J w i * A r b := by
  unfold eval contract
  calc
    _ = ∑ c ∈ J, (w c * A r c - (w c * A i c) * (A i b * A r b)) := by
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

private theorem eval_insert (A : R → C → ℤ) {J : Finset C} {b : C} (hb : b ∉ J)
    (w : C → ℤ) (r : R) : eval A (insert b J) w r = w b * A r b + eval A J w r := by
  simp only [eval, Finset.sum_insert hb]

private theorem eval_assign (A : R → C → ℤ) {J : Finset C} {b : C} (hb : b ∉ J)
    (w : C → ℤ) (v : ℤ) (r : R) :
    eval A (insert b J) (fun c => if c = b then v else w c) r = v * A r b + eval A J w r := by
  rw [eval_insert A hb]
  simp only [if_pos rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have ne : c ≠ b := fun eq => hb (eq ▸ hc)
  simp only [if_neg ne]

/-- Adjoin an original unit pivot to any actual-index basis after eliminating its row. -/
theorem lift_contracted_basis {A : R → C → ℤ} {S J : Finset C} {i : R} {b : C}
    (hb : b ∈ S) (unit : A i b * A i b = 1)
    (basis : ColumnBasis (contract A i b) (S.erase b) J) :
    ColumnBasis A S (insert b J) := by
  obtain ⟨sub,spans,indep⟩ := basis
  have hbJ : b ∉ J := fun h => (Finset.mem_erase.mp (sub h)).1 rfl
  refine ⟨Finset.insert_subset hb (sub.trans (Finset.erase_subset _ _)), ?_, ?_⟩
  · intro c hc
    by_cases hcb : c = b
    · subst c
      refine ⟨fun j => if j = b then 1 else 0,?_⟩
      intro r
      rw [eval_assign A hbJ (fun _ => 0) 1 r]
      simp [eval]
    · obtain ⟨w,hw⟩ := spans c (Finset.mem_erase.mpr ⟨hcb,hc⟩)
      let t := A i b * (A i c - eval A J w i)
      refine ⟨fun j => if j = b then t else w j,?_⟩
      intro r
      rw [eval_assign A hbJ]
      have eq := hw r
      rw [eval_contract] at eq
      unfold contract at eq
      dsimp [t]
      linear_combination eq
  · intro w hz
    have rest (r : R) : eval A J w r = -w b * A r b := by
      have e := hz r
      rw [eval_insert A hbJ] at e
      linarith
    have projected (r : R) : eval (contract A i b) J w r = 0 := by
      rw [eval_contract,rest,rest]
      calc
        _ = w b * A r b * (A i b * A i b - 1) := by ring
        _ = 0 := by rw [unit]; ring
    have vanish := indep w projected
    have zi : eval A J w i = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [vanish c hc,zero_mul]
    have wb : w b = 0 := by
      have e := hz i
      rw [eval_insert A hbJ,zi,add_zero] at e
      have nz : A i b ≠ 0 := by
        intro h
        simp [h] at unit
      exact (mul_eq_zero.mp e).resolve_right nz
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hj
    · exact wb
    · exact vanish c hj


section Sparse

variable [DecidableEq R]

def axis (i : R) (v : ℤ) (r : R) : ℤ := if r = i then v else 0

def Sign (v : ℤ) : Prop := v = 1 ∨ v = -1

def Atom (f : R → ℤ) : Prop :=
  f = 0 ∨ ∃ i v, Sign v ∧ f = axis i v

/-- Two signed atoms, including zero or a repeated row. A repeated row
represents zero or a doubled singleton. -/
def TwoSparse (f : R → ℤ) : Prop :=
  ∃ x y : R → ℤ, Atom x ∧ Atom y ∧ f = x + y

def Edge (f : R → ℤ) : Prop :=
  ∃ i j : R, ∃ a b : ℤ, i ≠ j ∧ Sign a ∧ Sign b ∧ f = axis i a + axis j b

private def remove (i : R) (p x : R → ℤ) (r : R) : ℤ := x r - p i * x i * p r

private theorem remove_add (i : R) (p x y : R → ℤ) :
    remove i p (x+y) = remove i p x + remove i p y := by
  funext r
  simp only [remove, Pi.add_apply]
  ring

private theorem remove_axis_other (i k : R) (p : R → ℤ) (t : ℤ) (hk : k ≠ i) :
    remove i p (axis k t) = axis k t := by
  funext r
  simp [remove,axis,hk.symm]

private theorem remove_axis_pivot {i j : R} (hij : i ≠ j) {a : ℤ} (ha : Sign a) (b t : ℤ) :
    remove i (axis i a + axis j b) (axis i t) = axis j (-a * t * b) := by
  funext r
  rcases ha with rfl | rfl
  all_goals by_cases ri : r = i
  all_goals by_cases rj : r = j
  all_goals simp_all [remove,axis]
  all_goals ring

private theorem remove_atom {i j : R} (hij : i ≠ j) {a b : ℤ} (ha : Sign a) (hb : Sign b)
    {x : R → ℤ} (hx : Atom x) : Atom (remove i (axis i a + axis j b) x) := by
  rcases hx with rfl | ⟨k,t,ht,rfl⟩
  · left
    funext r
    simp [remove]
  · by_cases hk : k = i
    · subst k
      right
      refine ⟨j,-a * t * b,?_,remove_axis_pivot hij ha b t⟩
      rcases ha with rfl | rfl
      all_goals rcases hb with rfl | rfl
      all_goals rcases ht with rfl | rfl
      all_goals norm_num [Sign]
    · exact Or.inr ⟨k,t,ht,remove_axis_other i k _ t hk⟩

/-- The whole enlarged sparse class is closed under contraction of a
two-row signed unit column, including the parallel-edge coincidence cases. -/
theorem twoSparse_contract {A : R → C → ℤ} {i j : R} {b c : C} {a d : ℤ}
    (hij : i ≠ j) (ha : Sign a) (hd : Sign d)
    (pivot : (fun r => A r b) = axis i a + axis j d) (hc : TwoSparse (fun r => A r c)) :
    TwoSparse (fun r => contract A i b r c) := by
  obtain ⟨x,y,hx,hy,eq⟩ := hc
  change TwoSparse (remove i (fun r => A r b) (fun r => A r c))
  rw [pivot,eq,remove_add]
  exact ⟨_,_,remove_atom hij ha hd hx,remove_atom hij ha hd hy,rfl⟩

private theorem nonedge_single {f : R → ℤ} (hc : TwoSparse f) (no : ¬Edge f) :
    f = 0 ∨ ∃ i v, -2 ≤ v ∧ v ≤ 2 ∧ f = axis i v := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hc
  rcases hx with rfl | ⟨i,a,ha,rfl⟩
  · rcases hy with rfl | ⟨j,b,hb,rfl⟩
    · exact Or.inl (zero_add _)
    · refine Or.inr ⟨j,b,?_,?_,zero_add _⟩
      all_goals rcases hb with rfl | rfl
      all_goals norm_num
  · rcases hy with rfl | ⟨j,b,hb,rfl⟩
    · refine Or.inr ⟨i,a,?_,?_,add_zero _⟩
      all_goals rcases ha with rfl | rfl
      all_goals norm_num
    · by_cases h : i = j
      · subst j
        refine Or.inr ⟨i,a+b,?_,?_,?_⟩
        · rcases ha with rfl | rfl
          all_goals rcases hb with rfl | rfl
          all_goals norm_num
        · rcases ha with rfl | rfl
          all_goals rcases hb with rfl | rfl
          all_goals norm_num
        · funext s
          by_cases e : s=i <;> simp [axis,e]
      · exact (no ⟨i,j,a,b,h,ha,hb,rfl⟩).elim

end Sparse

end W112.SignedColumnBasis
