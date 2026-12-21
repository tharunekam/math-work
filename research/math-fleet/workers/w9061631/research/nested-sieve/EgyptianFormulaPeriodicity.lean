import EgyptianRationalFunctionEscape
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Data.Nat.ModEq

/-! At any term count, the positive integral solutions supplied by a fixed
finite bank of rational-function recipes are eventually periodic in the
progression index. The symbolic Egyptian identity and positivity are
eventually constant. Only polynomial integrality contributes periods. -/

namespace EgyptianPolynomialRigidity

/-- A property of indices is eventually determined by an ordinary congruence. -/
def TailPeriodic (S : ℕ → Prop) : Prop :=
  ∃ d K : ℕ, 0<d ∧ ∀ i j : ℕ, K < i → K<j → i ≡ j [MOD d] → (S i ↔ S j)

private theorem per_const (P : Prop) : TailPeriodic (fun _ => P) :=
  ⟨1,0,by decide,fun _ _ _ _ _ => Iff.rfl⟩

private theorem per_congr {A B : ℕ → Prop} (a : TailPeriodic A)
    (h : ∃K : ℕ, ∀k : ℕ, K<k → (B k ↔ A k)) : TailPeriodic B := by
  obtain ⟨d,K,hd,eqs⟩ := a
  obtain ⟨T,agree⟩ := h
  refine ⟨d,max K T,hd,?_⟩
  intro i j hi hj mod
  exact (agree i (lt_of_le_of_lt (le_max_right _ _) hi)).trans
    ((eqs i j (lt_of_le_of_lt (le_max_left _ _) hi) (lt_of_le_of_lt (le_max_left _ _) hj) mod).trans
      (agree j (lt_of_le_of_lt (le_max_right _ _) hj)).symm)

private theorem per_combine {A B : ℕ → Prop} (a : TailPeriodic A) (b : TailPeriodic B)
    (op : Prop → Prop → Prop) : TailPeriodic (fun k => op (A k) (B k)) := by
  obtain ⟨d,K,hd,eqd⟩ := a
  obtain ⟨e,L,he,eqe⟩ := b
  refine ⟨d*e,max K L,Nat.mul_pos hd he,?_⟩
  intro i j hi hj h
  have h₁ := eqd i j (lt_of_le_of_lt (le_max_left _ _) hi)
    (lt_of_le_of_lt (le_max_left _ _) hj) (h.of_dvd (dvd_mul_right d e))
  have h₂ := eqe i j (lt_of_le_of_lt (le_max_right _ _) hi)
    (lt_of_le_of_lt (le_max_right _ _) hj) (h.of_dvd (dvd_mul_left e d))
  dsimp only; rw [propext h₁,propext h₂]

private theorem per_list_all {α : Type} (xs : List α) (S : α → ℕ → Prop)
    (h : ∀x∈xs, TailPeriodic (S x)) : TailPeriodic (fun k => ∀x∈xs, S x k) := by
  induction xs with
  | nil => simpa using per_const True
  | cons x xs ih =>
    simpa using per_combine (h x (by simp)) (ih (fun a ha => h a (by simp [ha]))) And

private theorem per_list_exists {α : Type} (xs : List α) (S : α → ℕ → Prop)
    (h : ∀x∈xs, TailPeriodic (S x)) : TailPeriodic (fun k => ∃x∈xs, S x k) := by
  induction xs with
  | nil => simpa using per_const False
  | cons x xs ih =>
    simpa using per_combine (h x (by simp)) (ih (fun a ha => h a (by simp [ha]))) Or

theorem rational_evaluation_congr (g : Polynomial ℚ) :
    ∃d : ℕ, 0<d ∧ ∀i j : ℕ, i ≡ j [MOD d] → ∃z : ℤ, g.eval (j:ℚ)=g.eval (i:ℚ)+z := by
  induction g using Polynomial.induction_on' with
  | add g f hg hf =>
    obtain ⟨d,hd,eqg⟩ := hg
    obtain ⟨e,he,eqf⟩ := hf
    refine ⟨d*e,Nat.mul_pos hd he,?_⟩
    intro i j h
    obtain ⟨u,eu⟩ := eqg i j (h.of_dvd (dvd_mul_right d e))
    obtain ⟨v,ev⟩ := eqf i j (h.of_dvd (dvd_mul_left e d))
    refine ⟨u+v,?_⟩
    simp only [Polynomial.eval_add]
    rw [eu,ev]
    push_cast
    ring
  | monomial a c =>
    refine ⟨c.den,c.den_pos,?_⟩
    intro i j h
    obtain ⟨z,hz⟩ := (h.pow a).dvd
    have dq : (j:ℚ)^a-(i:ℚ)^a=(c.den:ℚ)*z := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    simp only [Polynomial.eval_monomial,Int.cast_mul]
    calc
      c*(j:ℚ)^a = c*(i:ℚ)^a+c*((j:ℚ)^a-(i:ℚ)^a) := by ring
      _ = c*(i:ℚ)^a+(c*(c.den:ℚ))*(z:ℚ) := by rw [dq]; ring
      _ = _ := by rw [Rat.mul_den_eq_num]

theorem rational_integrality_periodic (g : Polynomial ℚ) :
    TailPeriodic (fun k => ∃z : ℤ, g.eval (k:ℚ)=z) := by
  obtain ⟨d,hd,eqs⟩ := rational_evaluation_congr g
  refine ⟨d,0,hd,?_⟩
  intro i j _ _ h
  obtain ⟨w,hw⟩ := eqs i j h
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u+w,by rw [hw,hu,Int.cast_add]⟩
  · rintro ⟨v,hv⟩
    refine ⟨v-w,?_⟩
    push_cast
    linarith

private theorem real_sign_periodic (g : Polynomial ℝ) :
    TailPeriodic (fun k => 0<g.eval (k:ℝ)) := by
  by_cases gz : g=0
  · subst g; simpa using per_const False
  obtain ⟨T,all⟩ := g.exists_max_root gz
  obtain ⟨K,gt⟩ := exists_nat_gt T
  have past (k : ℕ) (large : K<k) : ∀y, g.IsRoot y → y<(k:ℝ) :=
    fun y hy => (all y hy).trans_lt (gt.trans (by exact_mod_cast large))
  rcases le_total 0 g.leadingCoeff with pos|neg
  · apply per_congr (per_const True)
    exact ⟨K, fun k h => iff_true_intro (Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
      (past k h) pos)⟩
  · apply per_congr (per_const False)
    exact ⟨K, fun k h => iff_false_intro (not_lt_of_ge
      (Polynomial.eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos (past k h) neg).le)⟩

private theorem real_root_periodic (g : Polynomial ℝ) :
    TailPeriodic (fun k => g.IsRoot (k:ℝ)) := by
  by_cases gz : g=0
  · subst g; simpa [Polynomial.IsRoot] using per_const True
  obtain ⟨R,bounds⟩ := g.exists_max_root gz
  obtain ⟨K,gt⟩ := exists_nat_gt R
  apply per_congr (per_const False)
  refine ⟨K,fun k large => iff_false_intro (fun root => ?_)⟩
  exact (not_le_of_gt (gt.trans (by exact_mod_cast large))) (bounds k root)

private theorem eventual_nonroot (g : Polynomial ℚ) (nonzero : g≠0) :
    ∃K : ℕ, ∀k : ℕ, K<k → g.eval (k:ℚ)≠0 := by
  obtain ⟨R,bound⟩ := g.exists_max_root nonzero
  obtain ⟨K,gt⟩ := exists_nat_gt R
  exact ⟨K,fun k h e => (not_le_of_gt (gt.trans (by exact_mod_cast h))) (bound k e)⟩

/-- A genuinely nonpolynomial rational function can be integral only finitely often. -/
theorem nonpolynomial_integral_bounded (F : RationalFormula)
    (nonpoly : F.num≠F.den*F.quotient) :
    ∃K : ℕ, ∀k : ℕ, K<k → F.den.eval (k:ℚ)≠0 → ¬∃z : ℤ, F.value k=z := by
  obtain ⟨A,eqs⟩ := integer_ratio_eventually_agrees F.num F.den
  obtain ⟨B,miss⟩ := eventual_nonroot (F.num-F.den*F.quotient) (sub_ne_zero.mpr nonpoly)
  refine ⟨max A B,?_⟩
  intro k large den intg
  have eq := eqs k (lt_of_le_of_lt (le_max_left _ _) large) den intg
  apply miss k (lt_of_le_of_lt (le_max_right _ _) large)
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,sub_eq_zero]
  exact ((div_eq_iff den).mp eq).trans (mul_comm _ _)

private theorem per_rat_hits (ps : List (Polynomial ℚ)) (m P : ℕ) :
    TailPeriodic (fun k => rationalHits ps m P k) := by
  let rs := realPolys ps
  have sign := per_list_all rs (fun p k => 0<p.eval (k:ℝ)) (fun p _ => real_sign_periodic p)
  have root := real_root_periodic (defect rs m P)
  have integrals := per_list_all ps (fun p k => ∃z : ℤ, p.eval (k:ℚ)=z) (fun p _ => rational_integrality_periodic p)
  apply per_congr (per_combine integrals (per_combine sign root And) And)
  refine ⟨0,fun k _ => ?_⟩
  exact and_congr_right (fun _ => hits_iff_defect (mul_nonneg (Nat.cast_nonneg P) (Nat.cast_nonneg k)))

private def exactFormula (F : RationalFormula) : Prop := F.den≠0 ∧ F.num=F.den*F.quotient

private theorem per_exact_list (Fs : List RationalFormula) (all : ∀F∈Fs, exactFormula F) :
    ∃K : ℕ, ∀k : ℕ, K<k → ∀F∈Fs, F.den.eval (k:ℚ)≠0 ∧ F.value k=F.quotient.eval (k:ℚ) := by
  induction Fs with
  | nil => exact ⟨0,by simp⟩
  | cons F Fs ih =>
    obtain ⟨A,den⟩ := eventual_nonroot F.den (all F (by simp)).1
    obtain ⟨B,old⟩ := ih (fun G mem => all G (by simp [mem]))
    refine ⟨max A B,?_⟩
    intro k large G mem
    rcases List.mem_cons.mp mem with rfl|mem
    · have nz := den k (lt_of_le_of_lt (le_max_left _ _) large)
      refine ⟨nz,(div_eq_iff nz).mpr ?_⟩
      have iden := congrArg (fun p : Polynomial ℚ => p.eval (k:ℚ)) (all F (by simp)).2
      simpa only [Polynomial.eval_mul,mul_comm] using iden
    · exact old k (lt_of_le_of_lt (le_max_right _ _) large) G mem

private theorem exact_list_hits {Fs : List RationalFormula} {k m P : ℕ}
    (all : ∀F∈Fs, F.den.eval (k:ℚ)≠0 ∧ F.value k=F.quotient.eval (k:ℚ)) :
    ratioHits Fs m P k ↔ rationalHits (Fs.map RationalFormula.quotient) m P k := by
  have sums := ratio_sum_agrees Fs k (fun F mem => (all F mem).2)
  constructor
  · rintro ⟨vals,eqs⟩
    refine ⟨?_,?_,sums.trans eqs⟩
    · intro p mem
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp mem
      obtain ⟨_,z,_,ez⟩ := vals F hF
      exact ⟨z,(all F hF).2.symm.trans ez⟩
    · intro p mem
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp mem
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hg
      obtain ⟨_,z,pos,ez⟩ := vals F hF
      rw [quotient_eval_real,←(all F hF).2,ez]
      exact_mod_cast pos
  · rintro ⟨vals,pos,eqs⟩
    refine ⟨?_,sums.symm.trans eqs⟩
    intro F mem
    have memq : F.quotient∈Fs.map RationalFormula.quotient := List.mem_map.mpr ⟨F,mem,rfl⟩
    obtain ⟨z,ez⟩ := vals F.quotient memq
    have positive := pos (F.quotient.map (algebraMap ℚ ℝ)) (List.mem_map.mpr ⟨_,memq,rfl⟩)
    rw [quotient_eval_real,ez] at positive
    exact ⟨(all F mem).1,z,by exact_mod_cast positive,(all F mem).2.trans ez⟩

/-- The hit set of one rational-function tuple is eventually periodic,
including the legal requirement that every denominator value be an actual
positive integer at that index. -/
theorem rational_formula_hits_periodic (Fs : List RationalFormula) (m P : ℕ) :
    TailPeriodic (ratioHits Fs m P) := by
  by_cases good : ∀F∈Fs, exactFormula F
  · obtain ⟨K,values⟩ := per_exact_list Fs good
    exact per_congr (per_rat_hits _ m P) ⟨K,fun k large => exact_list_hits (values k large)⟩
  · push Not at good
    obtain ⟨F,hF,bad⟩ := good
    apply per_congr (per_const False)
    by_cases den : F.den=0
    · refine ⟨0,fun k _ => iff_false_intro (fun hit => ?_)⟩
      exact (hit.1 F hF).1 (by simp [den])
    · have nonpoly : F.num≠F.den*F.quotient := fun valid => bad ⟨den,valid⟩
      obtain ⟨K,never⟩ := nonpolynomial_integral_bounded F nonpoly
      refine ⟨K,fun k large => iff_false_intro (fun hit => ?_)⟩
      obtain ⟨nz,z,_,ez⟩ := hit.1 F hF
      exact never k large nz ⟨z,ez⟩

/-- A finite bank covers exactly a union of residue classes, up to a finite
initial interval. There is no restriction on the number of terms per tuple. -/
theorem rational_function_bank_hits_periodic (bank : List (List RationalFormula)) (m P : ℕ) :
    TailPeriodic (fun k => ∃Fs∈bank, ratioHits Fs m P k) :=
  per_list_exists bank (fun Fs => ratioHits Fs m P) (fun Fs _ => rational_formula_hits_periodic Fs m P)

end EgyptianPolynomialRigidity
