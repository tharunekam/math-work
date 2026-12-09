import EgyptianRationalFunctionEscape

/-! With repeated unit fractions allowed, the numerator is the exact minimum
number of terms in a finite rational-formula bank covering every prime of a
progression based at one. Any larger exact number is possible by dyadic splits. -/

namespace EgyptianPolynomialRigidity

noncomputable def coefficientSum : List ℕ → ℝ
  | [] => 0
  | c::cs => (c:ℝ)⁻¹+coefficientSum cs

private theorem double_coefficients (cs : List ℕ) :
    coefficientSum (cs.map (fun c => 2*c))=(1/2:ℝ)*coefficientSum cs := by
  induction cs with
  | nil => simp [coefficientSum]
  | cons c cs ih =>
    simp only [List.map_cons,coefficientSum,Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev,ih]
    ring

noncomputable def dyadicCoefficients : ℕ → List ℕ
  | 0 => [1]
  | k+1 => 2::(dyadicCoefficients k).map (fun c => 2*c)

private theorem dyadic_spec (k : ℕ) : (dyadicCoefficients k).length=k+1 ∧
    (∀c∈dyadicCoefficients k, 0<c) ∧ coefficientSum (dyadicCoefficients k)=1 := by
  induction k with
  | zero => simp [dyadicCoefficients,coefficientSum]
  | succ k ih =>
    refine ⟨by simp [dyadicCoefficients,ih.1],?_,?_⟩
    · intro c h
      rcases List.mem_cons.mp h with e|h
      · omega
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
        exact Nat.mul_pos (by decide) (ih.2.1 u hu)
    · simp only [dyadicCoefficients,coefficientSum,Nat.cast_ofNat,double_coefficients,ih.2.2]
      norm_num

private theorem leading_ones (r : ℕ) (cs : List ℕ) :
    coefficientSum (List.replicate r 1++cs)=(r:ℝ)+coefficientSum cs := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp [List.replicate_succ,coefficientSum,ih]
    <;> ring

theorem coefficients_for_exact_length {m h : ℕ} (hp : 0 < m) (room : m≤h) :
    ∃ cs : List ℕ, cs.length=h ∧ (∀c∈cs, 0<c) ∧ coefficientSum cs=m := by
  let r := m-1
  let k := h-m
  obtain ⟨size,positive,sum⟩ := dyadic_spec k
  refine ⟨List.replicate r 1++dyadicCoefficients k,?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,size]
    dsimp [r,k]; omega
  · intro c h
    rcases List.mem_append.mp h with front|rear
    · have e : c=1 := List.eq_of_mem_replicate front
      omega
    · exact positive c rear
  · rw [leading_ones,sum]
    exact_mod_cast (show r+1=m by dsimp [r]; omega)

noncomputable def scaledFormula (P c : ℕ) : RationalFormula :=
  ⟨Polynomial.C (c:ℚ)*(1+Polynomial.C (P:ℚ)*Polynomial.X),1⟩

private theorem scaled_at (P c k : ℕ) :
    (scaledFormula P c).value k=(c:ℚ)*(1+(P:ℚ)*k) := by
  simp [RationalFormula.value,scaledFormula]

private theorem scaled_sum (P k : ℕ) (cs : List ℕ) :
    ratioSum (cs.map (scaledFormula P)) k=coefficientSum cs/(1+(P:ℝ)*k) := by
  induction cs with
  | nil => simp [ratioSum,coefficientSum]
  | cons c cs ih =>
    change (((scaledFormula P c).value k:ℝ))⁻¹+ratioSum (cs.map (scaledFormula P)) k=
      ((c:ℝ)⁻¹+coefficientSum cs)/(1+(P:ℝ)*k)
    rw [scaled_at,ih]
    push_cast
    rw [mul_inv_rev,add_div]
    ring

theorem exact_length_bank_all_inputs {m h : ℕ} (hm : 0 < m) (room : m≤h) (P : ℕ) :
    ∃ Fs : List RationalFormula, Fs.length=h ∧ ∀ k : ℕ, ratioHits Fs m P k := by
  obtain ⟨cs,len,pos,sum⟩ := coefficients_for_exact_length hm room
  refine ⟨cs.map (scaledFormula P),by simpa using len,?_⟩
  intro k
  refine ⟨?_,by rw [scaled_sum,sum]⟩
  intro F hF
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hF
  have pc := pos c hc
  refine ⟨by simp [scaledFormula],(c:ℤ)*(1+(P:ℤ)*k),by positivity,?_⟩
  rw [scaled_at]
  push_cast
  ring

theorem finite_exact_bank_iff {m h P : ℕ} (hm : 0 < m) (hP : 0<P) :
    (∃ bank : List (List RationalFormula), (∀Fs∈bank, Fs.length=h) ∧
      ∀ k : ℕ, (1+P*k).Prime → ∃Fs∈bank, ratioHits Fs m P k) ↔ m≤h := by
  constructor
  · rintro ⟨bank,sizes,cover⟩
    by_contra! short
    obtain ⟨p,k,hp,_,name,escape⟩ := rational_function_bank_prime_escape bank hm hP
      (fun Fs hFs => by simpa only [sizes Fs hFs] using short) 0
    obtain ⟨Fs,mem,hit⟩ := cover k (name ▸ hp)
    exact escape Fs mem hit
  · intro room
    obtain ⟨Fs,len,hit⟩ := exact_length_bank_all_inputs hm room P
    refine ⟨[Fs],?_,fun k _ => ⟨Fs,by simp,hit k⟩⟩
    intro G mem
    have e : G=Fs := List.mem_singleton.mp mem
    simpa only [e] using len

end EgyptianPolynomialRigidity
