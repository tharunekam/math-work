import BoxSingleDiagonal

namespace E138Regularity.Higher
open Finset
open scoped BigOperators ComplexConjugate
open Classical

private theorem iter_conj_real (n : ℕ) (a : ℝ) : ((fun z:ℂ => conj z)^[n]) (a:ℂ)=a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,Complex.conj_ofReal]

private theorem all_real_vertices {m : ℕ} (s : (Fin m → Bool) → ℝ) :
    signedVertexProduct m (fun v => (s v:ℂ))=(∏ v,s v:ℝ) := by
  rw [signed_product_as_univ]
  simp only [iter_conj_real,Complex.ofReal_prod]

theorem real_vertex_scaling {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) (s : (Fin m → Bool) → ℝ) :
    endpointBoxAverage (fun v x => (s v:ℂ)*F v x)=
      ((∏ v,s v:ℝ):ℂ)*endpointBoxAverage F := by
  unfold endpointBoxAverage
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro e _
  simp only [boxVertexProduct,signed_vertex_mul,all_real_vertices]

/-- A distinguished low-norm vertex bounds the whole four-cube. The
other fifteen diagonal forms only have to be bounded by one. Scaling
the distinguished vertex by 2/δ forces the single-diagonal inequality
to choose it. This avoids sixteenth roots at the zero-energy boundary. -/
theorem distinguished_quartic_vertex {X : Type*} [Fintype X]
    (F : (Fin 4 → Bool) → (Fin 4 → X) → ℂ) (v₀ : Fin 4 → Bool) {δ : ℝ}
    (pos : 0<δ) (mixed : δ≤‖endpointBoxAverage F‖)
    (others : ∀ v, v≠v₀ → ‖endpointBoxAverage (fun _ : Fin 4 → Bool => F v)‖≤1) :
    δ^16 ≤ 32768*‖endpointBoxAverage (fun _ : Fin 4 → Bool => F v₀)‖ := by
  classical
  let c := 2/δ
  have cp : 0<c := by dsimp [c]; positivity
  let s (v:Fin 4 → Bool) : ℝ := if v=v₀ then c else 1
  let H := fun v x => (s v:ℂ)*F v x
  have product : (∏ v,s v)=c := by simp [s]
  have two : 2≤‖endpointBoxAverage H‖ := by
    change 2≤‖endpointBoxAverage (fun v x => (s v:ℂ)*F v x)‖
    rw [real_vertex_scaling,product,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos cp]
    calc
      (2:ℝ)=c*δ := by dsimp [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left mixed cp.le
  obtain ⟨v,good⟩ := box_single_diagonal H
  have forced : v=v₀ := by
    by_contra neq
    have unit : (fun _ : Fin 4 → Bool => H v)=(fun _ : Fin 4 → Bool => F v) := by
      funext label x
      simp [H,s,neq]
    rw [unit] at good
    linarith only [two,good,others v neq]
  subst v
  have sc := real_vertex_scaling (fun _ : Fin 4 → Bool => F v₀) (fun _ => c)
  have card : Fintype.card (Fin 4 → Bool)=16 := by decide
  have ed : endpointBoxAverage (fun _ : Fin 4 → Bool => H v₀)=
      ((c^16:ℝ):ℂ)*endpointBoxAverage (fun _ : Fin 4 → Bool => F v₀) := by
    simpa [H,s,card] using sc
  have t := two.trans good
  rw [ed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg cp.le 16)] at t
  have mult := mul_le_mul_of_nonneg_right t (pow_nonneg pos.le 16)
  have cancel : c^16*‖endpointBoxAverage (fun _ : Fin 4 → Bool => F v₀)‖*δ^16 =
      2^16*‖endpointBoxAverage (fun _ : Fin 4 → Bool => F v₀)‖ := by
    dsimp [c]
    field_simp [ne_of_gt pos] <;> ring
  rw [cancel] at mult
  linarith only [mult]

end E138Regularity.Higher
