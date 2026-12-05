import EmptyArcExtension

namespace W91.BoseQuarticBridge

open W91.EmptyArcExtension

noncomputable section

variable {M : ℕ} {E : Type*} [Field E]

/-- The multiplicative field element at a cyclic exponent. -/
def phase (e : ZMod M ≃+ Additive Eˣ) (a : ZMod M) : E :=
  ((Additive.toMul (e a) : Eˣ) : E)

theorem phase_add (e : ZMod M ≃+ Additive Eˣ) (a b : ZMod M) :
    phase e (a+b) = phase e a * phase e b := by
  simp only [phase, map_add]
  rfl

theorem phase_nat (e : ZMod M ≃+ Additive Eˣ) (i : ℕ) :
    phase e (i : ZMod M) = (phase e 1)^i := by
  induction i with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, phase, map_zero]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ, phase_add, ih, pow_succ]

theorem phase_injective (e : ZMod M ≃+ Additive Eˣ) :
    Function.Injective (phase e) := by
  intro a b h
  apply e.injective
  change Additive.toMul (e a) = Additive.toMul (e b)
  exact Units.ext h

theorem phase_pow_ne_one (e : ZMod M ≃+ Additive Eˣ) (i : ℕ) (hi : 0 < i) (hm : i < M) :
    (phase e 1)^i ≠ 1 := by
  intro he
  have hz : phase e (0 : ZMod M) = 1 := by simpa only [Nat.cast_zero, pow_zero] using phase_nat e 0
  have hcast : (i : ZMod M) = 0 := phase_injective e ((phase_nat e i).trans (he.trans hz.symm))
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hm, ZMod.val_zero] at hv
  omega

variable [NeZero M]

/-- Exponents on the trace-one affine line for the specified conjugation. -/
def ruler (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E) : Finset (ZMod M) := by
  classical
  exact Finset.univ.filter (fun a => phase e a + σ (phase e a) = 1)

theorem mem_ruler (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E) (a : ZMod M) :
    a ∈ ruler e σ ↔ phase e a + σ (phase e a) = 1 := by
  classical
  simp [ruler]

theorem mem_shift (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E) (a : ZMod M) (i : ℕ) :
    a+(i : ZMod M) ∈ ruler e σ ↔
    phase e a*(phase e 1)^i + σ (phase e a*(phase e 1)^i) = 1 := by
  rw [mem_ruler, phase_add, phase_nat]

/-- On a trace-one line, equality of both the product and its conjugate
determines the unordered pair. -/
theorem trace_ruler_sidon (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E) :
    IsSidon (ruler e σ : Set (ZMod M)) := by
  intro a ha b hb c hc d hd he
  have hconj (w : ZMod M) (hw : w ∈ ruler e σ) : σ (phase e w) = 1-phase e w := by
    have ht := (mem_ruler e σ w).mp hw
    linear_combination ht
  have hprod := congrArg (phase e) he
  rw [phase_add,phase_add] at hprod
  have hprod' := congrArg σ hprod
  simp only [map_mul, hconj a ha, hconj b hb, hconj c hc, hconj d hd] at hprod'
  have hsum : phase e a+phase e c=phase e b+phase e d := by
    linear_combination hprod-hprod'
  have hroots : (phase e a-phase e b)*(phase e a-phase e d)=0 := by
    linear_combination phase e a*hsum-hprod
  rcases mul_eq_zero.mp hroots with hab | had
  · have h₁ := sub_eq_zero.mp hab
    have h₂ : phase e c=phase e d := by linear_combination hsum-h₁
    exact Or.inl ⟨phase_injective e h₁,phase_injective e h₂⟩
  · have h₁ := sub_eq_zero.mp had
    have h₂ : phase e c=phase e b := by linear_combination hsum-h₁
    exact Or.inr ⟨phase_injective e h₁,phase_injective e h₂⟩

/-- A vanishing conjugate secant determinant forces the interior trace
whenever both endpoints have trace one. -/
theorem trace_hit_of_determinant (σ : E ≃+* E) (z A B : E) (hA : A ≠ 1)
    (hdet : (B-1)*(σ A-1)=(σ B-1)*(A-1))
    (hz : z+σ z=1) (hzA : z*A+σ (z*A)=1) : z*B+σ (z*B)=1 := by
  let C := (B-1)/(A-1)
  have hfix : σ C = C := secant_ratio_fixed σ A B hA hdet
  have hB : B-1=C*(A-1) := (div_mul_cancel₀ _ (sub_ne_zero.mpr hA)).symm
  have hB' := congrArg σ hB
  simp only [map_sub, map_one, map_mul, hfix] at hB'
  rw [map_mul] at hzA ⊢
  linear_combination z*hB + σ z*hB' + C*hzA + (1-C)*hz

/-- Either there is a marked endpoint pair and its interior mark forces
extension, or the endpoint difference itself is missing. -/
private theorem extend_of_forced_hit (S : Finset (ZMod M)) (hs : IsSidon (S : Set (ZMod M)))
    (L j : ℕ) (hL : L+1 < M) (hj : 0 < j) (hjL : j≤L)
    (hforce : ∀ w ∈ S, w+((L+1 : ℕ) : ZMod M) ∈ S → w+(j : ZMod M) ∈ S)
    (hstart : ∃ t, avoids S L t) : ∃ t, avoids S (L+1) t := by
  classical
  obtain ⟨t,ht⟩ := hstart
  by_cases hp : ∃ w ∈ S, w+((L+1 : ℕ) : ZMod M) ∈ S
  · obtain ⟨w,hw,he⟩ := hp
    exact extend_of_interior_mark S hs L j hL hj hjL w t hw he (hforce w hw he) ht
  · exact extend_of_missing_difference S L (fun w hw he => hp ⟨w,hw,he⟩) ht

/-- For an actual cyclic generator x and its conjugate y=x^q, the quartic
condition alone upgrades a 2q−1-site empty arc to 2q+2 sites. -/
theorem quartic_extends_trace_ruler (e : ZMod M ≃+ Additive Eˣ) (σ : E ≃+* E)
    (q : ℕ) (hq : 3 ≤ q) (hM : 2*q+2 < M)
    (x y : E) (hx : x=phase e 1) (hy : x^q=y) (hσx : σ x=y) (hσy : σ y=x)
    (hF : (x*y)*(x+y)^2-(x*y)^2-x*y-(x+y)=0)
    (hstart : ∃ t, avoids (ruler e σ) (2*q-1) t) :
    ∃ t, avoids (ruler e σ) (2*q+2) t := by
  let S := ruler e σ
  have hs := trace_ruler_sidon e σ
  have hg (i : ℕ) (hi : 0 < i) (him : i < M) : x^i ≠ 1 := by
    simpa only [hx] using phase_pow_ne_one e i hi him
  have hp : x^(2*q)=y^2 := by rw [Nat.mul_comm, pow_mul, hy]
  have hp₁ : x^(q+2)=y*x^2 := by rw [pow_add,hy]
  have hp₂ : x^(2*q+1)=x*y^2 := by rw [pow_succ,hp,mul_comm]
  have hp₃ : x^(2*q+2)=y^2*x^2 := by rw [pow_add,hp]
  have heq := conjugate_secant_identity x y
  rw [hF,mul_zero] at heq
  have he := sub_eq_zero.mp heq
  have hn : 2*q-1+1=2*q := by omega
  have hfirst (w : ZMod M) (h₀ : w ∈ S) (h₁ : w+((2*q-1+1 : ℕ) : ZMod M) ∈ S) :
      w+((q+2 : ℕ) : ZMod M) ∈ S := by
    rw [hn] at h₁
    have h := (mem_shift e σ w (2*q)).mp h₁
    rw [← hx,hp] at h
    apply (mem_shift e σ w (q+2)).mpr
    rw [← hx,hp₁]
    apply trace_hit_of_determinant σ (phase e w) (y^2) (y*x^2) (hp ▸ hg (2*q) (by omega) (by omega)) ?_
      ((mem_ruler e σ w).mp h₀) h
    simpa only [map_mul,map_pow,hσx,hσy,mul_comm] using he.symm
  have hlong := extend_of_forced_hit S hs (2*q-1) (q+2) (by omega) (by omega) (by omega) hfirst hstart
  rw [hn] at hlong
  have hsecond (w : ZMod M) (h₀ : w ∈ S) (h₁ : w+((2*q+1 : ℕ) : ZMod M) ∈ S) :
      w+((2 : ℕ) : ZMod M) ∈ S := by
    have h := (mem_shift e σ w (2*q+1)).mp h₁
    rw [← hx,hp₂] at h
    apply (mem_shift e σ w 2).mpr
    rw [← hx]
    apply trace_hit_of_determinant σ (phase e w) (x*y^2) (x^2) (hp₂ ▸ hg (2*q+1) (by omega) (by omega)) ?_
      ((mem_ruler e σ w).mp h₀) h
    simpa only [map_mul,map_pow,hσx,hσy,mul_comm] using he.symm
  obtain ⟨v,hv⟩ := extend_of_forced_hit S hs (2*q) 2 (by omega) (by omega) (by omega) hsecond hlong
  refine extend_of_missing_difference S (2*q+1) ?_ hv
  intro w hw hhit
  have ht := (mem_ruler e σ w).mp hw
  have h := (mem_shift e σ w (2*q+2)).mp hhit
  rw [← hx,hp₃] at h
  have hfixed : σ (y^2*x^2)=y^2*x^2 := by rw [map_mul,map_pow,map_pow,hσx,hσy,mul_comm]
  rw [map_mul,hfixed,← add_mul,ht,one_mul] at h
  exact hg (2*q+2) (by omega) hM (hp₃.trans h)

end

end W91.BoseQuarticBridge
