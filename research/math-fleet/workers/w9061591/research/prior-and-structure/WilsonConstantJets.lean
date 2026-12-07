import WilsonMaxwellShell

namespace W9061591.MaxwellJets
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell

abbrev OrientedPair := {p : Axis × Axis // p.1 < p.2}

private noncomputable def component {m : ℕ} (v : OrientedPair → Color m) (a b : Axis) : Color m :=
  if h : a < b then v ⟨(a,b),h⟩ else if h : b < a then -v ⟨(b,a),h⟩ else 0

private theorem component_swap {m : ℕ} (v : OrientedPair → Color m) (a b : Axis) :
    component v a b = -component v b a := by
  rcases lt_trichotomy a b with h | rfl | h
  · simp [component,h,not_lt_of_gt h]
  · simp [component]
  · simp [component,h,not_lt_of_gt h]

private noncomputable def constantJet {m : ℕ} (v : OrientedPair → Color m) : TwoJet m 0 :=
  fun a b => ContinuousMultilinearMap.uncurry0 ℝ Spacetime (component v a b)

private theorem constantJet_onShell {m : ℕ} (v : OrientedPair → Color m) : OnShell (constantJet v) := by
  have pd (a b i : Axis) (x : Spacetime) : partialD i (diagonal (constantJet v a b)) x = 0 := by
    change fderiv ℝ (fun _ : Spacetime => component v a b) x _ = 0
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro a b f σ
    rfl
  · intro a b
    apply ContinuousMultilinearMap.ext
    intro f
    exact component_swap v a b
  · intro a b c x
    simp only [pd,add_zero]
  · intro b x
    simp only [pd,Finset.sum_const_zero]

private noncomputable def readJet {m : ℕ} (A : shell m 0) (p : OrientedPair) : Color m :=
  A.val p.val.1 p.val.2 0

private theorem diagonal_zero {m : ℕ} (A : shell m 0) (a : Axis) : A.val a a 0 = 0 := by
  have anti := ((mem_shell A.val).mp A.property).2.1
  have h : A.val a a 0 = -A.val a a 0 := congrArg (fun F : Tensor m 0 => F 0) (anti a a)
  have hh : (2 : ℝ) • A.val a a 0 = 0 := by
    rw [two_smul]
    calc
      A.val a a 0 + A.val a a 0 = -A.val a a 0 + A.val a a 0 := congrArg (fun y => y + A.val a a 0) h
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

noncomputable def constantJetEquiv (m : ℕ) : shell m 0 ≃ₗ[ℝ] (OrientedPair → Color m) where
  toFun := readJet
  invFun v := ⟨constantJet v,(mem_shell _).mpr (constantJet_onShell v)⟩
  left_inv A := by
    apply Subtype.ext
    funext a b
    apply ContinuousMultilinearMap.ext
    intro f
    have eq : f = 0 := Subsingleton.elim _ _
    subst f
    change component (readJet A) a b = A.val a b 0
    rcases lt_trichotomy a b with h | rfl | h
    · simp [component,h,readJet]
    · simpa [component] using (diagonal_zero A a).symm
    · have anti := ((mem_shell A.val).mp A.property).2.1
      have hab : A.val a b 0 = -A.val b a 0 := congrArg (fun F : Tensor m 0 => F 0) (anti a b)
      simpa [component,h,not_lt_of_gt h,readJet] using hab.symm
  right_inv v := by
    funext p
    change component v p.val.1 p.val.2 = v p
    simp [component,p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem orientedPair_card : Fintype.card OrientedPair = 6 := by decide

theorem constantJet_finrank (m : ℕ) : Module.finrank ℝ (shell m 0) = 6*m := by
  have h := (constantJetEquiv m).finrank_eq
  simpa [Module.finrank_pi_fintype,Color,orientedPair_card] using h
theorem coordinates_rank_zero {g : GaugeGroup} (B : Coordinates g) : B.rank 0 = 6*B.m := by
  have hS : B.shell 0 = shell B.m 0 := by
    apply Submodule.ext
    intro A
    exact (B.shell_iff 0 A).trans (mem_shell A).symm
  calc
    B.rank 0 = Module.finrank ℝ (B.shell 0) := by
      simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis (B.basis 0)).symm
    _ = Module.finrank ℝ (shell B.m 0) := congrArg (fun S : Submodule ℝ (TwoJet B.m 0) => Module.finrank ℝ S) hS
    _ = 6*B.m := constantJet_finrank B.m

end W9061591.MaxwellJets
