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

omit [DecidableEq C] in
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
  simp only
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


omit [DecidableEq C] in
/-- Every vector in the original integral image has a unique coefficient
function on the chosen indices, extended by zero away from the basis. -/
theorem ColumnBasis.unique_coordinates {A : R → C → ℤ} {S J : Finset C}
    (basis : ColumnBasis A S J) (v : C → ℤ) :
    ∃! w : C → ℤ, (∀ c, c ∉ J → w c = 0) ∧ ∀ r, eval A J w r = eval A S v r := by
  classical
  obtain ⟨_,span,indep⟩ := basis
  let p (c : C) : C → ℤ := if h : c ∈ S then Classical.choose (span c h) else 0
  have valid (c : C) (hc : c ∈ S) (r : R) : eval A J (p c) r = A r c := by
    simpa [p,hc] using Classical.choose_spec (span c hc) r
  let w (j : C) : ℤ := if j ∈ J then ∑ c ∈ S, v c * p c j else 0
  have outside (j : C) (hj : j ∉ J) : w j = 0 := by simp [w,hj]
  have represents (r : R) : eval A J w r = eval A S v r := by
    calc
      eval A J w r = ∑ j ∈ J, ∑ c ∈ S, v c * (p c j * A r j) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [w, if_pos hj, Finset.sum_mul, mul_assoc]
      _ = ∑ c ∈ S, v c * eval A J (p c) r := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        unfold eval
        rw [Finset.mul_sum]
      _ = eval A S v r := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [valid c hc]
  refine ⟨w,⟨outside,represents⟩,?_⟩
  rintro z ⟨zo,zr⟩
  have rel (r : R) : eval A J (fun j => z j - w j) r = 0 := by
    calc
      _ = eval A J z r - eval A J w r := by
        simpa only [eval,sub_mul,Finset.sum_sub_distrib]
      _ = 0 := by rw [zr,represents,sub_self]
  have eq := indep _ rel
  funext c
  by_cases hc : c ∈ J
  · have e := eq c hc
    exact sub_eq_zero.mp e
  · rw [zo c hc,outside c hc]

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

omit [DecidableEq R] in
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

omit [DecidableEq C] in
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


omit [DecidableEq R] in
private theorem lift_singleton_basis {A : R → C → ℤ} {S J : Finset C} {b : C} {i : R}
    (hb : b ∈ S) (nz : A i b ≠ 0)
    (mult : ∀ c ∈ S, A i c ≠ 0 → ∃ t : ℤ, ∀ r, t * A r b = A r c)
    (basis : ColumnBasis A (S.filter fun c => A i c = 0) J) :
    ColumnBasis A S (insert b J) := by
  obtain ⟨sub,span,indep⟩ := basis
  have hbJ : b ∉ J := fun h => nz (Finset.mem_filter.mp (sub h)).2
  refine ⟨Finset.insert_subset hb (sub.trans (Finset.filter_subset _ _)),?_,?_⟩
  · intro c hc
    by_cases z : A i c = 0
    · obtain ⟨w,hw⟩ := span c (Finset.mem_filter.mpr ⟨hc,z⟩)
      refine ⟨fun j => if j = b then 0 else w j,?_⟩
      intro r
      rw [eval_assign A hbJ,zero_mul,zero_add,hw]
    · obtain ⟨t,ht⟩ := mult c hc z
      refine ⟨fun j => if j = b then t else 0,?_⟩
      intro r
      rw [eval_assign A hbJ (fun _ => 0)]
      simpa [eval] using ht r
  · intro w hz
    have rest : eval A J w i = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      rw [(Finset.mem_filter.mp (sub hc)).2,mul_zero]
    have e := hz i
    rw [eval_insert A hbJ,rest,add_zero] at e
    have wb := (mul_eq_zero.mp e).resolve_right nz
    have zJ (r : R) : eval A J w r = 0 := by
      have v := hz r
      simpa only [eval_insert A hbJ,wb,zero_mul,zero_add] using v
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hm
    · exact wb
    · exact indep w zJ c hm

private theorem nonedge_at {f : R → ℤ} {i : R} (s : TwoSparse f) (no : ¬Edge f) (nz : f i ≠ 0) :
    -2 ≤ f i ∧ f i ≤ 2 ∧ f = axis i (f i) := by
  obtain z | ⟨j,t,lo,hi,eq⟩ := nonedge_single s no
  · exact (nz (by rw [z]; rfl)).elim
  · have ij : i = j := by
      by_contra h
      exact nz (by simpa [axis,h] using congrFun eq i)
    subst j
    have val : f i = t := by simpa [axis] using congrFun eq i
    rw [val]
    exact ⟨lo,hi,eq⟩

private theorem coefficient_multiple {u v : ℤ} (u0 : u ≠ 0) (v0 : v ≠ 0)
    (ul : -2 ≤ u) (uh : u ≤ 2) (vl : -2 ≤ v) (vh : v ≤ 2)
    (preferred : Sign v → Sign u) : ∃ t : ℤ, t*u = v := by
  by_cases h : Sign u
  · rcases h with rfl | rfl
    · exact ⟨v,by ring⟩
    · exact ⟨-v,by ring⟩
  · have h' : ¬Sign v := fun s => h (preferred s)
    change ¬(u = 1 ∨ u = -1) at h
    change ¬(v = 1 ∨ v = -1) at h'
    have eq : v = u ∨ v = -u := by omega
    rcases eq with rfl | rfl
    · exact ⟨1,by ring⟩
    · exact ⟨-1,by ring⟩

private theorem chooseOnRows (N : ℕ) :
    ∀ (I : Finset R) (S : Finset C) (A : R → C → ℤ), I.card ≤ N →
      (∀ r c, c ∈ S → A r c ≠ 0 → r ∈ I) →
      (∀ c ∈ S, TwoSparse (fun r => A r c)) → ∃ J, ColumnBasis A S J := by
  induction N with
  | zero =>
    intro I S A budget supp _
    have empty : I = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨∅,Finset.empty_subset _,?_,?_⟩
    · intro c hc
      refine ⟨fun _ => 0,?_⟩
      intro r
      have z : A r c = 0 := by
        by_contra h
        have v := supp r c hc h
        simp [empty] at v
      simp [eval,z]
    · simp
  | succ N rec =>
    intro I S A budget supp sparse
    by_cases edge : ∃ b ∈ S, Edge (fun r => A r b)
    · obtain ⟨b,hb,i,j,a,d,hij,ha,hd,pivot⟩ := edge
      have val : A i b = a := by simpa [axis,hij] using congrFun pivot i
      have unit : A i b * A i b = 1 := by
        rw [val]
        rcases ha with rfl | rfl <;> norm_num
      have nz : A i b ≠ 0 := by intro z; simp [z] at unit
      have hi := supp i b hb nz
      have next : (I.erase i).card ≤ N := by rw [Finset.card_erase_of_mem hi]; omega
      have support (r : R) (c : C) (hc : c ∈ S.erase b) (hn : contract A i b r c ≠ 0) :
          r ∈ I.erase i := by
        have hcs := (Finset.mem_erase.mp hc).2
        apply Finset.mem_erase.mpr
        constructor
        · rintro rfl
          apply hn
          calc
            contract A r b r c = A r c * (1 - A r b * A r b) := by unfold contract; ring
            _ = 0 := by rw [unit]; ring
        · by_contra h
          have van (t : C) (ht : t ∈ S) : A r t = 0 := by
            by_contra bad
            exact h (supp r t ht bad)
          exact hn (by simp [contract,van c hcs,van b hb])
      obtain ⟨J,hJ⟩ := rec (I.erase i) (S.erase b) (contract A i b) next support
        (fun c hc => twoSparse_contract hij ha hd pivot (sparse c (Finset.mem_erase.mp hc).2))
      exact ⟨insert b J,lift_contracted_basis hb unit hJ⟩
    · by_cases hit : ∃ c ∈ S, ∃ i, A i c ≠ 0
      · obtain ⟨c,hc,i,hci⟩ := hit
        obtain ⟨b,hb,bnz,best⟩ :
            ∃ b ∈ S, A i b ≠ 0 ∧ ∀ j ∈ S, Sign (A i j) → Sign (A i b) := by
          by_cases one : ∃ j ∈ S, Sign (A i j)
          · obtain ⟨j,hj,sg⟩ := one
            refine ⟨j,hj,?_,fun _ _ _ => sg⟩
            rcases sg with h | h <;> omega
          · exact ⟨c,hc,hci,fun j hj sg => (one ⟨j,hj,sg⟩).elim⟩
        have hi := supp i b hb bnz
        have next : (I.erase i).card ≤ N := by rw [Finset.card_erase_of_mem hi]; omega
        let T := S.filter fun c => A i c = 0
        have support (r : R) (j : C) (hj : j ∈ T) (ne : A r j ≠ 0) : r ∈ I.erase i := by
          obtain ⟨hs,z⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_erase.mpr ⟨fun eq => ne (eq ▸ z),supp r j hs ne⟩
        obtain ⟨J,hJ⟩ := rec (I.erase i) T A next support
          (fun j hj => sparse j (Finset.mem_filter.mp hj).1)
        refine ⟨insert b J,lift_singleton_basis hb bnz ?_ hJ⟩
        intro j hj jnz
        have atone (k : C) (hk : k ∈ S) (knz : A i k ≠ 0) :=
          nonedge_at (sparse k hk) (fun e => edge ⟨k,hk,e⟩) knz
        obtain ⟨bl,bu,beq⟩ := atone b hb bnz
        obtain ⟨jl,ju,jeq⟩ := atone j hj jnz
        obtain ⟨t,ht⟩ := coefficient_multiple bnz jnz bl bu jl ju (best j hj)
        refine ⟨t,?_⟩
        intro r
        by_cases ri : r = i
        · subst r
          exact ht
        · have bz : A r b = 0 := by simpa [axis,ri] using congrFun beq r
          have jz : A r j = 0 := by simpa [axis,ri] using congrFun jeq r
          rw [bz,jz,mul_zero]
      · refine ⟨∅,Finset.empty_subset _,?_,?_⟩
        · intro c hc
          refine ⟨fun _ => 0,?_⟩
          intro r
          have z : A r c = 0 := by
            by_contra h
            exact hit ⟨c,hc,r,h⟩
          simp [eval,z]
        · simp

/-- A finite family of two-sparse signed integer columns contains an integral
basis of its own column lattice, even when this lattice is not primitive. -/
theorem twoSparse_columnBasis [Fintype R] (A : R → C → ℤ) (S : Finset C)
    (sparse : ∀ c ∈ S, TwoSparse (fun r => A r c)) :
    ∃ J, ColumnBasis A S J :=
  chooseOnRows _ Finset.univ S A (le_refl _) (fun r _ _ _ => Finset.mem_univ r) sparse


/-- Ordinary signed-unit incidence columns of support at most two are admissible. -/
theorem twoSparse_of_card_le_two [Fintype R] (f : R → ℤ)
    (sg : ∀ r, f r ≠ 0 → Sign (f r))
    (degree : (Finset.univ.filter (fun r => f r ≠ 0)).card ≤ 2) :
    TwoSparse f := by
  classical
  let S := Finset.univ.filter fun r => f r ≠ 0
  have mem (r : R) : r ∈ S ↔ f r ≠ 0 := by simp [S]
  by_cases ne : S.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have gi := sg i ((mem i).mp hi)
    by_cases two : (S.erase i).Nonempty
    · have size : (S.erase i).card = 1 := by
        have pos := Finset.card_pos.mpr two
        rw [Finset.card_erase_of_mem hi] at pos ⊢
        change S.card ≤ 2 at degree
        omega
      obtain ⟨j,seteq⟩ := Finset.card_eq_one.mp size
      have hj : j ∈ S.erase i := seteq ▸ Finset.mem_singleton_self j
      obtain ⟨ji,js⟩ := Finset.mem_erase.mp hj
      refine ⟨axis i (f i),axis j (f j),Or.inr ⟨i,_,gi,rfl⟩,Or.inr ⟨j,_,sg j ((mem j).mp js),rfl⟩,?_⟩
      funext r
      by_cases ri : r=i
      · subst r
        simp [axis,ji.symm]
      · by_cases rj : r=j
        · subst r
          simp [axis,ji]
        · have z : f r = 0 := by
            by_contra h
            have hr := Finset.mem_erase.mpr ⟨ri,(mem r).mpr h⟩
            exact rj (Finset.mem_singleton.mp (seteq ▸ hr))
          simp [axis,ri,rj,z]
    · refine ⟨axis i (f i),0,Or.inr ⟨i,_,gi,rfl⟩,Or.inl rfl,?_⟩
      funext r
      by_cases ri : r=i
      · subst r
        simp [axis]
      · have z : f r = 0 := by
          by_contra h
          exact two ⟨r,Finset.mem_erase.mpr ⟨ri,(mem r).mpr h⟩⟩
        simp [axis,ri,z]
  · refine ⟨0,0,Or.inl rfl,Or.inl rfl,?_⟩
    funext r
    have h : f r = 0 := by
      by_contra nz
      exact ne ⟨r,(mem r).mpr nz⟩
    simpa using h

/-- In particular no primitivity hypothesis is needed to select actual
columns from a finite signed incidence matrix of column degree at most two. -/
theorem degree_two_columnBasis [Fintype R] (A : R → C → ℤ) (S : Finset C)
    (signs : ∀ c ∈ S, ∀ r, A r c ≠ 0 → Sign (A r c))
    (degree : ∀ c ∈ S, (Finset.univ.filter (fun r => A r c ≠ 0)).card ≤ 2) :
    ∃ J, ColumnBasis A S J :=
  twoSparse_columnBasis A S (fun c hc => twoSparse_of_card_le_two _ (signs c hc) (degree c hc))

end Sparse

end W112.SignedColumnBasis
