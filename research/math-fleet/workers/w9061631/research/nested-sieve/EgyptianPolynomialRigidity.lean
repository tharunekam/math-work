import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A direct obstruction on the original unit fractions. Any real-polynomial
tuple with integer values at zero yields only finitely many positive solutions
to m/(1+Pt) when m exceeds its number of terms. -/

namespace EgyptianPolynomialRigidity

noncomputable def floorValue : List (ℝ → ℝ) → ℝ → ℝ
  | [], _ => 1
  | g::gs, t => min (g t) (floorValue gs t)

noncomputable def reciprocalSum : List (ℝ → ℝ) → ℝ → ℝ
  | [], _ => 0
  | g::gs, t => (g t)⁻¹+reciprocalSum gs t

private theorem continuous_floor (gs : List (ℝ → ℝ)) (h : ∀g∈gs, Continuous g) :
    Continuous (floorValue gs) := by
  induction gs with
  | nil => exact continuous_const
  | cons g gs ih =>
    exact (h g (by simp)).min (ih (fun f hf => h f (by simp [hf])))

private theorem le_floor (gs : List (ℝ → ℝ)) (t v : ℝ) :
    v≤floorValue gs t ↔ v≤1 ∧ ∀g∈gs, v≤g t := by
  induction gs with
  | nil => simp [floorValue]
  | cons g gs ih => simpa only [floorValue,le_min_iff,ih,List.forall_mem_cons] using
      (show (v≤g t ∧ v≤1 ∧ ∀f∈gs, v≤f t) ↔ v≤1 ∧ v≤g t ∧ ∀f∈gs, v≤f t by tauto)

private theorem positive_floor (gs : List (ℝ → ℝ)) (t : ℝ) :
    0<floorValue gs t ↔ ∀g∈gs, 0<g t := by
  induction gs with
  | nil => simp [floorValue]
  | cons g gs ih => simp only [floorValue,lt_min_iff,ih,List.forall_mem_cons]

private theorem sum_nonnegative (gs : List (ℝ → ℝ)) (t : ℝ) (pos : ∀g∈gs, 0<g t) :
    0≤reciprocalSum gs t := by
  induction gs with
  | nil => exact le_rfl
  | cons g gs ih =>
    exact add_nonneg (inv_nonneg.mpr (pos g (by simp)).le)
      (ih (fun f hf => pos f (by simp [hf])))

private theorem term_le_sum (gs : List (ℝ → ℝ)) (t : ℝ) (pos : ∀g∈gs, 0<g t) :
    ∀g∈gs, (g t)⁻¹≤reciprocalSum gs t := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro f mem
    have old := fun w hw => pos w (List.mem_cons_of_mem g hw)
    rcases List.mem_cons.mp mem with e|e
    · subst f
      exact le_add_of_nonneg_right (sum_nonnegative gs t old)
    · exact (ih old f e).trans (le_add_of_nonneg_left (inv_nonneg.mpr (pos g (by simp)).le))

private theorem sum_le_count (gs : List (ℝ → ℝ)) (t : ℝ) (unit : ∀g∈gs, 1≤g t) :
    reciprocalSum gs t ≤ (gs.length:ℝ) := by
  induction gs with
  | nil => simp [reciprocalSum]
  | cons g gs ih =>
    have hg := unit g (by simp)
    have hp : 0<g t := by linarith
    have one : (g t)⁻¹≤1 := by
      rw [←one_div]
      exact (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hg)
    have tail := ih (fun f hf => unit f (by simp [hf]))
    simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,reciprocalSum,add_comm (gs.length:ℝ) 1]
      using add_le_add one tail

/-- Positivity at a single point propagates to zero for a continuous
unit-fraction identity on the interval. The minimum cannot enter (0,1/m). -/
theorem positive_at_zero {gs : List (ℝ → ℝ)} {m P T : ℝ}
    (hc : ∀g∈gs, Continuous g) (hm : 1 ≤ m) (hP : 0≤P) (hT : 0≤T)
    (top : ∀g∈gs, 0<g T)
    (identity : ∀ t∈Set.Icc 0 T, (∀g∈gs, 0<g t) →
      reciprocalSum gs t=m/(1+P*t)) :
    ∀g∈gs, 0<g 0 := by
  have mp : 0 < m := by linarith
  have barrier (t : ℝ) (ht : t∈Set.Icc 0 T) (pos : ∀g∈gs, 0<g t) :
      1/m≤floorValue gs t := by
    apply (le_floor gs t _).mpr
    refine ⟨(div_le_iff₀ mp).mpr (by simpa using hm),?_⟩
    intro g hg
    have nn : 1≤1+P*t := by nlinarith [mul_nonneg hP ht.1]
    have cap : reciprocalSum gs t ≤ m := (identity t ht pos).le.trans (div_le_self mp.le nn)
    have inv := (term_le_sum gs t pos g hg).trans cap
    have product : 1 ≤ m*(g t) := (div_le_iff₀ (pos g hg)).mp (by simpa only [one_div] using inv)
    exact (div_le_iff₀ mp).mpr (by nlinarith only [product])
  apply (positive_floor gs 0).mp
  by_contra! bad
  let c := (1/m)/2
  have cpos : 0<c := by dsimp [c]; positivity
  have clow : c<1/m := by dsimp [c]; have := one_div_pos.mpr mp; linarith
  have endval := barrier T ⟨hT,le_rfl⟩ top
  have middle : c∈Set.Icc (floorValue gs 0) (floorValue gs T) :=
    ⟨bad.trans cpos.le,clow.le.trans endval⟩
  obtain ⟨t,ht,et⟩ := intermediate_value_Icc hT (continuous_floor gs hc).continuousOn middle
  have ft : 0<floorValue gs t := by rw [et]; exact cpos
  have impossible := barrier t ht ((positive_floor gs t).mp ft)
  rw [et] at impossible
  exact (not_le_of_gt clow) impossible

theorem no_continuous_identity {gs : List (ℝ → ℝ)} {m P T : ℝ}
    (hc : ∀g∈gs, Continuous g) (hm : 1 ≤ m) (surplus : (gs.length:ℝ) < m)
    (hP : 0≤P) (hT : 0≤T) (top : ∀g∈gs, 0<g T)
    (ints : ∀g∈gs, ∃z : ℤ, g 0=z)
    (identity : ∀ t∈Set.Icc 0 T, (∀g∈gs, 0<g t) →
      reciprocalSum gs t=m/(1+P*t)) : False := by
  have pos := positive_at_zero hc hm hP hT top identity
  have unit : ∀g∈gs, 1≤g 0 := by
    intro f hf
    obtain ⟨z,ez⟩ := ints f hf
    have hz : 0<(z:ℝ) := by simpa only [←ez] using pos f hf
    have zp : 0<z := by exact_mod_cast hz
    rw [ez]
    exact_mod_cast (show (1:ℤ)≤z by omega)
  have bound := sum_le_count gs 0 unit
  have at0 := identity 0 ⟨le_rfl,hT⟩ pos
  simp only [mul_zero,add_zero,div_one] at at0
  linarith

noncomputable def functions (ps : List (Polynomial ℝ)) : List (ℝ → ℝ) := ps.map (fun p t => p.eval t)

noncomputable def denominatorProduct : List (Polynomial ℝ) → Polynomial ℝ
  | [] => 1
  | p::ps => p*denominatorProduct ps

noncomputable def clearedSum : List (Polynomial ℝ) → Polynomial ℝ
  | [] => 0
  | p::ps => denominatorProduct ps+p*clearedSum ps

private theorem product_positive (ps : List (Polynomial ℝ)) (t : ℝ)
    (h : ∀p∈ps, 0<p.eval t) : 0<(denominatorProduct ps).eval t := by
  induction ps with
  | nil => simp [denominatorProduct]
  | cons p ps ih =>
    simpa only [denominatorProduct,Polynomial.eval_mul] using
      mul_pos (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem sum_cleared (ps : List (Polynomial ℝ)) (t : ℝ) (h : ∀p∈ps, 0<p.eval t) :
    reciprocalSum (functions ps) t * (denominatorProduct ps).eval t=(clearedSum ps).eval t := by
  induction ps with
  | nil => simp [functions,reciprocalSum,denominatorProduct,clearedSum]
  | cons p ps ih =>
    have nz := (h p (by simp)).ne'
    have old := ih (fun q hq => h q (by simp [hq]))
    change ((p.eval t)⁻¹+reciprocalSum (functions ps) t)*
      (p*denominatorProduct ps).eval t=(denominatorProduct ps+p*clearedSum ps).eval t
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul]
    calc
      _ = ((p.eval t)⁻¹*(p.eval t))*(denominatorProduct ps).eval t+
          (p.eval t)*(reciprocalSum (functions ps) t*(denominatorProduct ps).eval t) := by ring
      _ = _ := by rw [inv_mul_cancel₀ nz,one_mul,old]

noncomputable def defect (ps : List (Polynomial ℝ)) (m P : ℝ) : Polynomial ℝ :=
  Polynomial.C m*denominatorProduct ps -
    (1+Polynomial.C P*Polynomial.X)*clearedSum ps

noncomputable def hits (ps : List (Polynomial ℝ)) (m P t : ℝ) : Prop :=
  (∀p∈ps, 0<p.eval t) ∧ reciprocalSum (functions ps) t=m/(1+P*t)

private theorem defect_at {ps : List (Polynomial ℝ)} {m P t : ℝ} (pt : 0≤P*t)
    (h : hits ps m P t) : (defect ps m P).IsRoot t := by
  obtain ⟨pos,hit⟩ := h
  have transport : reciprocalSum (functions ps) t*(1+P*t)=m :=
    (eq_div_iff (by linarith : 1+P*t≠0)).mp hit
  have calc' : m*(denominatorProduct ps).eval t=(1+P*t)*(clearedSum ps).eval t := by
    rw [←transport,←sum_cleared ps t pos]
    ring
  change (defect ps m P).eval t=0
  simp only [defect,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
    Polynomial.eval_one,Polynomial.eval_X,sub_eq_zero]
  exact calc'

/-- Clearing the Egyptian identity at a nonnegative index preserves exactly
its polynomial defect once every evaluated denominator is positive. -/
theorem hits_iff_defect {ps : List (Polynomial ℝ)} {m P t : ℝ} (pt : 0≤P*t) :
    hits ps m P t ↔ (∀p∈ps, 0<p.eval t) ∧ (defect ps m P).IsRoot t := by
  constructor
  · exact fun hit => ⟨hit.1,defect_at pt hit⟩
  · rintro ⟨pos,root⟩
    refine ⟨pos,?_⟩
    change (defect ps m P).eval t=0 at root
    simp only [defect,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
      Polynomial.eval_one,Polynomial.eval_X,sub_eq_zero] at root
    apply (eq_div_iff (by linarith : 1+P*t≠0)).mpr
    apply mul_right_cancel₀ (product_positive ps t pos).ne'
    calc
      _ = (1+P*t)*(reciprocalSum (functions ps) t*(denominatorProduct ps).eval t) := by ring
      _ = _ := by rw [sum_cleared ps t pos]; exact root.symm

theorem polynomial_hits_bounded (ps : List (Polynomial ℝ)) {m P : ℝ} (hm : 1 ≤ m)
    (surplus : (ps.length:ℝ) < m) (hP : 0≤P) (ints : ∀p∈ps, ∃z : ℤ, p.eval 0=z) :
    ∃ R : ℝ, ∀ t : ℝ, R<t → ¬hits ps m P t := by
  by_cases any : ∃T : ℝ, 0≤T ∧ hits ps m P T
  · obtain ⟨T,hT,top⟩ := any
    have ne : defect ps m P≠0 := by
      intro ident
      have incl {g} (hg : g∈functions ps) : ∃p∈ps, (fun t => p.eval t)=g :=
        List.mem_map.mp hg
      apply no_continuous_identity (gs:=functions ps) (m:=m) (P:=P) (T:=T)
        (fun g hg => by obtain ⟨p,_,rfl⟩ := incl hg; exact p.continuous) hm
        (by simpa [functions] using surplus) hP hT
        (fun g hg => by obtain ⟨p,hp,rfl⟩ := incl hg; exact top.1 p hp)
        (fun g hg => by obtain ⟨p,hp,rfl⟩ := incl hg; exact ints p hp)
      intro t ht pos
      have ppos : ∀p∈ps, 0<p.eval t :=
        fun p hp => pos (fun x => p.eval x) (List.mem_map.mpr ⟨p,hp,rfl⟩)
      have root := congrArg (fun F : Polynomial ℝ => F.eval t) ident
      simp only [defect,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,
        Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_zero,sub_eq_zero] at root
      apply (eq_div_iff (by nlinarith [mul_nonneg hP ht.1] : 1+P*t≠0)).mpr
      apply mul_right_cancel₀ (product_positive ps t ppos).ne'
      calc
        _ = (1+P*t)*(reciprocalSum (functions ps) t*(denominatorProduct ps).eval t) := by ring
        _ = _ := by rw [sum_cleared ps t ppos]; exact root.symm
    obtain ⟨R,all⟩ := (defect ps m P).exists_max_root ne
    refine ⟨max R 0,?_⟩
    intro t gt hit
    have pos := lt_of_le_of_lt (le_max_right _ _) gt
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left _ _) gt))
      (all t (defect_at (mul_nonneg hP pos.le) hit))
  · exact ⟨0,fun t ht h => any ⟨t,ht.le,h⟩⟩

end EgyptianPolynomialRigidity
